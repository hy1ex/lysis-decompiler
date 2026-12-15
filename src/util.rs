// Low-level helpers: byte conversion matching Java BitConverter/DataInputStream semantics.

pub fn to_int16(b: &[u8], off: usize) -> i16 {
    let mut r = (b[off] as i32) & 0xff;
    r |= ((b[off + 1] as i32) & 0xff) << 8;
    (r & 0xffff) as i16
}

pub fn to_uint16(b: &[u8], off: usize) -> i32 {
    let mut r = (b[off + 1] as i32) & 0xff;
    r |= ((b[off] as i32) & 0xff) << 8;
    r & 0xffff
}

pub fn to_int32(b: &[u8], off: usize) -> i32 {
    let mut r = (b[off] as i32) & 0xff;
    r |= ((b[off + 1] as i32) & 0xff) << 8;
    r |= ((b[off + 2] as i32) & 0xff) << 16;
    r |= ((b[off + 3] as i32) & 0xff) << 24;
    r
}

pub fn to_uint32(b: &[u8], off: usize) -> u32 {
    to_int32(b, off) as u32
}

pub fn to_single(b: &[u8], off: usize) -> f32 {
    let be = u32::from_be_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]]);
    f32::from_bits(be)
}

pub struct Reader<'a> {
    pub data: &'a [u8],
    pub pos: usize,
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Reader { data, pos: 0 }
    }
    pub fn new_at(data: &'a [u8], pos: usize) -> Self {
        Reader { data, pos }
    }
    pub fn read_u8(&mut self) -> u8 {
        let v = self.data[self.pos];
        self.pos += 1;
        v
    }
    pub fn read_byte(&mut self) -> i8 {
        let v = self.data[self.pos] as i8;
        self.pos += 1;
        v
    }
    pub fn skip(&mut self, n: usize) {
        self.pos += n;
    }
    pub fn read_u32(&mut self) -> u32 {
        let v = to_uint32(self.data, self.pos);
        self.pos += 4;
        v
    }
    pub fn read_i32(&mut self) -> i32 {
        let v = to_int32(self.data, self.pos);
        self.pos += 4;
        v
    }
    pub fn read_u16(&mut self) -> i32 {
        let v = to_uint16(self.data, self.pos);
        self.pos += 2;
        v
    }
    pub fn read_i16(&mut self) -> i16 {
        let v = to_int16(self.data, self.pos);
        self.pos += 2;
        v
    }
}

// Java String.split("%")-like helper (drops trailing empty strings).
pub fn split_percent(s: &str) -> Vec<&str> {
    let mut parts: Vec<&str> = s.split('%').collect();
    while let Some(p) = parts.last() {
        if p.is_empty() {
            parts.pop();
        } else {
            break;
        }
    }
    parts
}

pub fn is_valid_code_point(v: i32) -> bool {
    v >= 0 && v <= 0x10FFFF
}

// Java regex: ^\.\d+\.(\d+)(.)(\d+)$
pub fn match_public_operator(s: &str) -> Option<(String, char, String)> {
    let bytes: Vec<char> = s.chars().collect();
    if bytes.is_empty() || bytes[0] != '.' {
        return None;
    }
    let mut i = 1;
    let start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == start || i >= bytes.len() || bytes[i] != '.' {
        return None;
    }
    i += 1;
    let g1s = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == g1s || i >= bytes.len() {
        return None;
    }
    let g1: String = bytes[g1s..i].iter().collect();
    let g2 = bytes[i];
    i += 1;
    let g3s = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == g3s || i != bytes.len() {
        return None;
    }
    let g3: String = bytes[g3s..i].iter().collect();
    // Java: `.` matches any char, but also must match the full string with one character.
    Some((g1, g2, g3))
}

// Java regex: ^operator(.)\(([^:]+):,([^:]+):\)$
pub fn match_symbols_operator(s: &str) -> Option<char> {
    if !s.starts_with("operator") || !s.ends_with(")\u{0}") && !s.ends_with(")") {
        // fall through handled below
    }
    let chars: Vec<char> = s.chars().collect();
    if chars.len() < 16 {
        return None;
    }
    let prefix: String = chars[0..8].iter().collect();
    if prefix != "operator" {
        return None;
    }
    let op = chars[8];
    if chars[9] != '(' {
        return None;
    }
    // find ":" then "," then ":" then ")"
    let mut i = 10;
    let s1 = i;
    while i < chars.len() && chars[i] != ':' {
        i += 1;
    }
    if i == s1 || i >= chars.len() || chars[i] != ':' {
        return None;
    }
    i += 1;
    if i >= chars.len() || chars[i] != ',' {
        return None;
    }
    i += 1;
    let s2 = i;
    while i < chars.len() && chars[i] != ':' {
        i += 1;
    }
    if i == s2 || i >= chars.len() || chars[i] != ':' {
        return None;
    }
    i += 1;
    if i >= chars.len() || chars[i] != ')' {
        return None;
    }
    if i + 1 != chars.len() {
        return None;
    }
    Some(op)
}

// Java regex: \.\d+\..+
pub fn matches_dotted_address_name(s: &str) -> bool {
    let chars: Vec<char> = s.chars().collect();
    if chars.is_empty() || chars[0] != '.' {
        return false;
    }
    let mut i = 1;
    let start = i;
    while i < chars.len() && chars[i].is_ascii_digit() {
        i += 1;
    }
    if i == start || i >= chars.len() || chars[i] != '.' {
        return false;
    }
    i += 1;
    i < chars.len()
}
