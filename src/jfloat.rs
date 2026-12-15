// Port of OpenJDK's FloatingDecimal float formatting so output matches Java's Float.toString.

const EXP_SHIFT: i32 = 52;
const FRACT_HOB: i64 = 1i64 << 52;
const EXP_ONE: i64 = (1023i64) << 52;
const MAX_SMALL_BIN_EXP: i32 = 62;
const MIN_SMALL_BIN_EXP: i32 = -21;
const SINGLE_EXP_SHIFT: i32 = 23;
const SINGLE_FRACT_HOB: i32 = 1 << 23;
const FLOAT_SIGNIF_BIT_MASK: i32 = 0x007fffff;
const FLOAT_EXP_BIT_MASK: i32 = 0x7f800000;
const FLOAT_SIGN_BIT_MASK: i32 = -2147483648i32; // 0x80000000
const DOUBLE_SIGNIF_BIT_MASK: i64 = 0x000fffffffffffff;
const DOUBLE_EXP_BIT_MASK: i64 = 0x7ff0000000000000;
const DOUBLE_SIGN_BIT_MASK: i64 = -9223372036854775808i64; // 0x8000000000000000
const EXP_BIAS: i32 = 1023;

const SMALL_5_POW: [i32; 14] = [
    1, 5, 25, 125, 625, 3125, 15625, 78125, 390625, 1953125, 9765625, 48828125, 244140625, 1220703125,
];

const LONG_5_POW: [i64; 27] = [
    1,
    5,
    25,
    125,
    625,
    3125,
    15625,
    78125,
    390625,
    1953125,
    9765625,
    48828125,
    244140625,
    1220703125,
    6103515625,
    30517578125,
    152587890625,
    762939453125,
    3814697265625,
    19073486328125,
    95367431640625,
    476837158203125,
    2384185791015625,
    11920928955078125,
    59604644775390625,
    298023223876953125,
    1490116119384765625,
];

const N_5_BITS: [i32; 27] = [
    0, 3, 5, 7, 10, 12, 14, 17, 19, 21, 24, 26, 28, 31, 33, 35, 38, 40, 42, 45, 47, 49, 52, 54, 56, 59, 61,
];

const INSIGNIFICANT_DIGITS_NUMBER: [i32; 64] = [
    0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 10,
    10, 10, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18,
    18, 18, 19,
];

#[derive(Clone, Debug)]
struct Big {
    v: Vec<u32>, // little endian, canonical (no trailing zero words)
}

impl Big {
    fn zero() -> Big {
        Big { v: Vec::new() }
    }
    fn is_zero(&self) -> bool {
        self.v.is_empty()
    }
    fn trim(&mut self) {
        while let Some(&0) = self.v.last() {
            self.v.pop();
        }
    }
    fn from_u64(x: u64) -> Big {
        let mut b = Big { v: vec![x as u32, (x >> 32) as u32] };
        b.trim();
        b
    }
    fn cmp(&self, o: &Big) -> i32 {
        if self.v.len() != o.v.len() {
            return if self.v.len() < o.v.len() { -1 } else { 1 };
        }
        for i in (0..self.v.len()).rev() {
            if self.v[i] != o.v[i] {
                return if self.v[i] < o.v[i] { -1 } else { 1 };
            }
        }
        0
    }
    fn add(&self, o: &Big) -> Big {
        let n = self.v.len().max(o.v.len());
        let mut r = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.v.get(i).unwrap_or(&0) as u64;
            let b = *o.v.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            r.push(s as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            r.push(carry as u32);
        }
        Big { v: r }
    }
    fn sub(&self, o: &Big) -> Big {
        let mut r = Vec::with_capacity(self.v.len());
        let mut borrow: i64 = 0;
        for i in 0..self.v.len() {
            let a = self.v[i] as i64;
            let b = *o.v.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r.push(d as u32);
        }
        let mut b = Big { v: r };
        b.trim();
        b
    }
    fn mul_small(&mut self, m: u32) {
        if self.v.is_empty() {
            return;
        }
        let mut carry: u64 = 0;
        for w in self.v.iter_mut() {
            let p = (*w as u64) * (m as u64) + carry;
            *w = p as u32;
            carry = p >> 32;
        }
        if carry != 0 {
            self.v.push(carry as u32);
        }
        self.trim();
    }
    fn shl(&mut self, bits: usize) {
        if self.v.is_empty() || bits == 0 {
            return;
        }
        let words = bits / 32;
        let bc = bits % 32;
        if bc != 0 {
            let mut carry: u32 = 0;
            for w in self.v.iter_mut() {
                let nw = (*w << bc) | carry;
                carry = *w >> (32 - bc);
                *w = nw;
            }
            if carry != 0 {
                self.v.push(carry);
            }
        }
        if words > 0 {
            let mut nv = vec![0u32; words];
            nv.extend_from_slice(&self.v);
            self.v = nv;
        }
        self.trim();
    }
    fn pow5(p5: i32) -> Big {
        let mut b = Big { v: vec![1] };
        for _ in 0..p5 {
            b.mul_small(5);
        }
        b
    }
    fn pow52(p5: i32, p2: i32) -> Big {
        let mut b = Big::pow5(p5);
        if p2 > 0 {
            b.shl(p2 as usize);
        }
        b
    }
    fn mul_pow52(&self, p5: i32, p2: i32) -> Big {
        let mut b = self.clone();
        for _ in 0..p5 {
            b.mul_small(5);
        }
        if p2 > 0 {
            b.shl(p2 as usize);
        }
        b
    }
    fn normalization_bias(&self) -> i32 {
        let top = *self.v.last().unwrap();
        let zeros = top.leading_zeros() as i32;
        if zeros < 4 {
            28 + zeros
        } else {
            zeros - 4
        }
    }
    fn quo_rem_iteration(&mut self, s: &Big) -> i32 {
        let mut q = 0;
        while self.cmp(s) >= 0 {
            *self = self.sub(s);
            q += 1;
        }
        self.mul_small(10);
        q
    }
}

struct Formatted {
    is_negative: bool,
    dec_exponent: i32,
    digits: Vec<u8>,
}

fn estimate_dec_exp(fract_bits: i64, bin_exp: i32) -> i32 {
    let d2 = f64::from_bits((EXP_ONE | (fract_bits & DOUBLE_SIGNIF_BIT_MASK)) as u64);
    let d = (d2 - 1.5) * 0.289529654 + 0.176091259 + (bin_exp as f64) * 0.301029995663981;
    let dbits = d.to_bits() as i64;
    let exponent = (((dbits & DOUBLE_EXP_BIT_MASK) >> EXP_SHIFT) as i32) - EXP_BIAS;
    let is_negative = (dbits & DOUBLE_SIGN_BIT_MASK) != 0;
    if exponent >= 0 && exponent < 52 {
        let mask = DOUBLE_SIGNIF_BIT_MASK >> exponent;
        let r = (((dbits & DOUBLE_SIGNIF_BIT_MASK) | FRACT_HOB) >> (EXP_SHIFT - exponent)) as i32;
        return if is_negative {
            if (mask & dbits) == 0 {
                -r
            } else {
                -r - 1
            }
        } else {
            r
        };
    } else if exponent < 0 {
        if (dbits & !DOUBLE_SIGN_BIT_MASK) == 0 {
            return 0;
        }
        return if is_negative { -1 } else { 0 };
    }
    d as i32
}

fn insignificant_digits_for_pow2(p2: i32) -> i32 {
    if p2 > 1 && (p2 as usize) < INSIGNIFICANT_DIGITS_NUMBER.len() {
        INSIGNIFICANT_DIGITS_NUMBER[p2 as usize]
    } else {
        0
    }
}

fn develop_long_digits(dec_exponent_in: i32, mut lvalue: i64, insignificant: i32) -> Formatted {
    let mut dec_exponent = dec_exponent_in;
    if insignificant != 0 {
        let pow10 = LONG_5_POW[insignificant as usize] << insignificant;
        let residue = lvalue % pow10;
        lvalue /= pow10;
        dec_exponent += insignificant;
        if residue >= (pow10 >> 1) {
            lvalue += 1;
        }
    }
    let mut rev: Vec<u8> = Vec::new();
    let mut c: i64;
    if lvalue <= i32::MAX as i64 {
        let mut ivalue = lvalue as i32;
        c = (ivalue % 10) as i64;
        ivalue /= 10;
        while c == 0 {
            dec_exponent += 1;
            c = (ivalue % 10) as i64;
            ivalue /= 10;
        }
        while ivalue != 0 {
            rev.push(c as u8);
            dec_exponent += 1;
            c = (ivalue % 10) as i64;
            ivalue /= 10;
        }
        rev.push(c as u8);
    } else {
        c = lvalue % 10;
        lvalue /= 10;
        while c == 0 {
            dec_exponent += 1;
            c = lvalue % 10;
            lvalue /= 10;
        }
        while lvalue != 0 {
            rev.push(c as u8);
            dec_exponent += 1;
            c = lvalue % 10;
            lvalue /= 10;
        }
        rev.push(c as u8);
    }
    rev.reverse();
    Formatted { is_negative: false, dec_exponent: dec_exponent + 1, digits: rev }
}

fn dtoa(bin_exp_in: i32, fract_bits_in: i64, n_significant_bits: i32, is_compatible_format: bool) -> Formatted {
    let bin_exp = bin_exp_in;
    let mut fract_bits = fract_bits_in;
    let tail_zeros = fract_bits.trailing_zeros() as i32;
    let n_fract_bits = EXP_SHIFT + 1 - tail_zeros;
    let n_tiny_bits = 0i32.max(n_fract_bits - bin_exp - 1);

    if bin_exp <= MAX_SMALL_BIN_EXP && bin_exp >= MIN_SMALL_BIN_EXP {
        if n_tiny_bits < LONG_5_POW.len() as i32
            && (n_fract_bits + N_5_BITS[n_tiny_bits as usize]) < 64
        {
            if n_tiny_bits == 0 {
                let insignificant = if bin_exp > n_significant_bits {
                    insignificant_digits_for_pow2(bin_exp - n_significant_bits - 1)
                } else {
                    0
                };
                if bin_exp >= EXP_SHIFT {
                    fract_bits <<= (bin_exp - EXP_SHIFT) as u32;
                } else {
                    fract_bits >>= (EXP_SHIFT - bin_exp) as u32;
                }
                return develop_long_digits(0, fract_bits, insignificant);
            }
        }
    }

    let mut dec_exp = estimate_dec_exp(fract_bits, bin_exp);
    let b5 = 0.max(-dec_exp);
    let mut b2 = b5 + n_tiny_bits + bin_exp;
    let s5 = 0.max(dec_exp);
    let mut s2 = s5 + n_tiny_bits;
    let m5 = b5;
    let mut m2 = b2 - n_significant_bits;

    fract_bits >>= tail_zeros as u32;
    b2 -= n_fract_bits - 1;
    let common2factor = b2.min(s2);
    b2 -= common2factor;
    s2 -= common2factor;
    m2 -= common2factor;
    if n_fract_bits == 1 {
        m2 -= 1;
    }
    if m2 < 0 {
        b2 -= m2;
        s2 -= m2;
        m2 = 0;
    }

    let n5bits = |v: i32| -> i32 {
        if (v as usize) < N_5_BITS.len() {
            N_5_BITS[v as usize]
        } else {
            v * 3
        }
    };
    let b_bits = n_fract_bits + b2 + n5bits(b5);
    let ten_s_bits = s2 + 1 + n5bits(s5 + 1);

    let mut digits: Vec<u8> = Vec::new();
    let mut low: bool;
    let mut high: bool;
    let mut low_digit_difference: i64;

    if b_bits < 64 && ten_s_bits < 64 {
        if b_bits < 32 && ten_s_bits < 32 {
            let mut b: i32 = (fract_bits as i32)
                .wrapping_mul(SMALL_5_POW[b5 as usize])
                .wrapping_shl(b2 as u32);
            let s: i32 = SMALL_5_POW[s5 as usize].wrapping_shl(s2 as u32);
            let mut m: i32 = SMALL_5_POW[m5 as usize].wrapping_shl(m2 as u32);
            let tens = s.wrapping_mul(10);
            let mut q = b / s;
            b = 10i32.wrapping_mul(b % s);
            m = m.wrapping_mul(10);
            low = b < m;
            high = b.wrapping_add(m) > tens;
            if q == 0 && !high {
                dec_exp -= 1;
            } else {
                digits.push(q as u8);
            }
            if !is_compatible_format || dec_exp < -3 || dec_exp >= 8 {
                high = false;
                low = false;
            }
            while !low && !high {
                q = b / s;
                b = 10i32.wrapping_mul(b % s);
                m = m.wrapping_mul(10);
                low = b < m;
                high = b.wrapping_add(m) > tens;
                digits.push(q as u8);
            }
            low_digit_difference = ((b << 1) as i64) - (tens as i64);
        } else {
            let mut b: i64 = fract_bits
                .wrapping_mul(LONG_5_POW[b5 as usize])
                .wrapping_shl(b2 as u32);
            let s: i64 = LONG_5_POW[s5 as usize].wrapping_shl(s2 as u32);
            let mut m: i64 = LONG_5_POW[m5 as usize].wrapping_shl(m2 as u32);
            let tens = s.wrapping_mul(10);
            let mut q = (b / s) as i32;
            b = 10i64.wrapping_mul(b % s);
            m = m.wrapping_mul(10);
            low = b < m;
            high = b.wrapping_add(m) > tens;
            if q == 0 && !high {
                dec_exp -= 1;
            } else {
                digits.push(q as u8);
            }
            if !is_compatible_format || dec_exp < -3 || dec_exp >= 8 {
                high = false;
                low = false;
            }
            while !low && !high {
                q = (b / s) as i32;
                b = 10i64.wrapping_mul(b % s);
                m = m.wrapping_mul(10);
                if m > 0 {
                    low = b < m;
                    high = b.wrapping_add(m) > tens;
                } else {
                    low = true;
                    high = true;
                }
                digits.push(q as u8);
            }
            low_digit_difference = b.wrapping_shl(1).wrapping_sub(tens);
        }
    } else {
        let mut sval = Big::pow52(s5, s2);
        let shift_bias = sval.normalization_bias();
        sval.shl(shift_bias as usize);
        let mut bval = Big::from_u64(fract_bits as u64).mul_pow52(b5, b2 + shift_bias);
        let mut mval = Big::pow52(m5 + 1, m2 + shift_bias + 1);
        let tensval = Big::pow52(s5 + 1, s2 + shift_bias + 1);

        let mut q = bval.quo_rem_iteration(&sval);
        low = bval.cmp(&mval) < 0;
        high = tensval.cmp(&bval.add(&mval)) <= 0;
        if q == 0 && !high {
            dec_exp -= 1;
        } else {
            digits.push(q as u8);
        }
        if !is_compatible_format || dec_exp < -3 || dec_exp >= 8 {
            high = false;
            low = false;
        }
        while !low && !high {
            q = bval.quo_rem_iteration(&sval);
            mval.mul_small(10);
            low = bval.cmp(&mval) < 0;
            high = tensval.cmp(&bval.add(&mval)) <= 0;
            digits.push(q as u8);
        }
        if high && low {
            bval.shl(1);
            low_digit_difference = bval.cmp(&tensval) as i64;
        } else {
            low_digit_difference = 0;
        }
    }

    let first_digit_index = 0usize;
    let n_digits = digits.len();
    let mut dec_exponent = dec_exp + 1;

    if high {
        if low {
            if low_digit_difference == 0 {
                if (digits[first_digit_index + n_digits - 1] & 1) != 0 {
                    // roundup
                    let mut i = first_digit_index + n_digits - 1;
                    let mut q = digits[i];
                    let mut done = false;
                    if q == 9 {
                        while q == 9 && i > first_digit_index {
                            digits[i] = 0;
                            i -= 1;
                            q = digits[i];
                        }
                        if q == 9 {
                            dec_exponent += 1;
                            digits[first_digit_index] = 1;
                            done = true;
                        }
                    }
                    if !done {
                        digits[i] = q + 1;
                    }
                }
            } else if low_digit_difference > 0 {
                let mut i = first_digit_index + n_digits - 1;
                let mut q = digits[i];
                let mut done = false;
                if q == 9 {
                    while q == 9 && i > first_digit_index {
                        digits[i] = 0;
                        i -= 1;
                        q = digits[i];
                    }
                    if q == 9 {
                        dec_exponent += 1;
                        digits[first_digit_index] = 1;
                        done = true;
                    }
                }
                if !done {
                    digits[i] = q + 1;
                }
            }
        } else {
            let mut i = first_digit_index + n_digits - 1;
            let mut q = digits[i];
            let mut done = false;
            if q == 9 {
                while q == 9 && i > first_digit_index {
                    digits[i] = 0;
                    i -= 1;
                    q = digits[i];
                }
                if q == 9 {
                    dec_exponent += 1;
                    digits[first_digit_index] = 1;
                    done = true;
                }
            }
            if !done {
                digits[i] = q + 1;
            }
        }
    }

    Formatted { is_negative: false, dec_exponent, digits }
}

fn get_chars(f: &Formatted) -> String {
    let mut result = String::new();
    let digits = &f.digits;
    let n_digits = digits.len();
    let dec_exponent = f.dec_exponent;
    if f.is_negative {
        result.push('-');
    }
    if dec_exponent > 0 && dec_exponent < 8 {
        let char_length = n_digits.min(dec_exponent as usize);
        for i in 0..char_length {
            result.push((digits[i] + b'0') as char);
        }
        if char_length < dec_exponent as usize {
            for _ in 0..(dec_exponent as usize - char_length) {
                result.push('0');
            }
            result.push_str(".0");
        } else {
            result.push('.');
            if char_length < n_digits {
                for i in char_length..n_digits {
                    result.push((digits[i] + b'0') as char);
                }
            } else {
                result.push('0');
            }
        }
    } else if dec_exponent <= 0 && dec_exponent > -3 {
        result.push_str("0.");
        if dec_exponent != 0 {
            for _ in 0..(-dec_exponent) {
                result.push('0');
            }
        }
        for i in 0..n_digits {
            result.push((digits[i] + b'0') as char);
        }
    } else {
        result.push((digits[0] + b'0') as char);
        result.push('.');
        if n_digits > 1 {
            for i in 1..n_digits {
                result.push((digits[i] + b'0') as char);
            }
        } else {
            result.push('0');
        }
        result.push('E');
        let e: i32;
        if dec_exponent <= 0 {
            result.push('-');
            e = -dec_exponent + 1;
        } else {
            e = dec_exponent - 1;
        }
        if e <= 9 {
            result.push((e + b'0' as i32) as u8 as char);
        } else if e <= 99 {
            result.push((e / 10 + b'0' as i32) as u8 as char);
            result.push((e % 10 + b'0' as i32) as u8 as char);
        } else {
            result.push((e / 100 + b'0' as i32) as u8 as char);
            let e2 = e % 100;
            result.push((e2 / 10 + b'0' as i32) as u8 as char);
            result.push((e2 % 10 + b'0' as i32) as u8 as char);
        }
    }
    result
}

pub fn java_float_to_string(f: f32) -> String {
    let fbits = f.to_bits() as i32;
    let is_negative = (fbits & FLOAT_SIGN_BIT_MASK) != 0;
    let mut fract_bits = fbits & FLOAT_SIGNIF_BIT_MASK;
    let mut bin_exp = (fbits & FLOAT_EXP_BIT_MASK) >> SINGLE_EXP_SHIFT;
    if bin_exp == (FLOAT_EXP_BIT_MASK >> SINGLE_EXP_SHIFT) {
        if fract_bits == 0 {
            return if is_negative { "-Infinity".to_string() } else { "Infinity".to_string() };
        } else {
            return "NaN".to_string();
        }
    }
    let n_significant_bits: i32;
    if bin_exp == 0 {
        if fract_bits == 0 {
            return if is_negative { "-0.0".to_string() } else { "0.0".to_string() };
        }
        let leading_zeros = (fract_bits as u32).leading_zeros() as i32;
        let shift = leading_zeros - (31 - SINGLE_EXP_SHIFT);
        fract_bits = fract_bits.wrapping_shl(shift as u32);
        bin_exp = 1 - shift;
        n_significant_bits = 32 - leading_zeros;
    } else {
        fract_bits |= SINGLE_FRACT_HOB;
        n_significant_bits = SINGLE_EXP_SHIFT + 1;
    }
    bin_exp -= 127;
    let mut fmt = dtoa(bin_exp, ((fract_bits as i64) << (EXP_SHIFT - SINGLE_EXP_SHIFT)) as i64, n_significant_bits, true);
    fmt.is_negative = is_negative;
    get_chars(&fmt)
}
