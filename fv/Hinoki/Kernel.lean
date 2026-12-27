import Machine.Segment
import Hinoki.Bytes
import Hinoki.Accumulate

/-! The linked x86-64 AVX2 instance of trace_packing::accumulate_shifted.
Offsets are relative to the function. Comments are disassembly for readers.
The executable check supplies the actual bytes to Lean. -/
namespace Hinoki.Kernel
open Isa Isa.Core

def code : List Byte := [
  0x41, 0x57,                                -- +000  push   r15
  0x41, 0x56,                                -- +002  push   r14
  0x41, 0x55,                                -- +004  push   r13
  0x41, 0x54,                                -- +006  push   r12
  0x53,                                      -- +008  push   rbx
  0x48, 0x81, 0xec, 0x00, 0x08, 0x00, 0x00,  -- +009  sub    rsp,0x800
  0x48, 0x89, 0xd3,                          -- +010  mov    rbx,rdx
  0x49, 0x89, 0xfe,                          -- +013  mov    r14,rdi
  0x48, 0x89, 0xe7,                          -- +016  mov    rdi,rsp
  0xba, 0x00, 0x08, 0x00, 0x00,              -- +019  mov    edx,0x800
  0xff, 0x15, 0x4c, 0xb3, 0x1f, 0x00,        -- +01e  call   QWORD PTR [rip+0x1fb34c]
  0x31, 0xc0,                                -- +024  xor    eax,eax
  0x48, 0x8d, 0x0d, 0xd3, 0xd9, 0x1f, 0x00,  -- +026  lea    rcx,[rip+0x1fd9d3]
  0xba, 0x87, 0x00, 0x00, 0x00,              -- +02d  mov    edx,0x87
  0xc4, 0xe1, 0xf9, 0x6e, 0xc2,              -- +032  vmovq  xmm0,rdx
  0xeb, 0x17,                                -- +037  jmp    12eb50
  0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,  -- +039  nop    DWORD PTR [rax+0x0]
  0x48, 0x83, 0xc0, 0x10,                    -- +040  add    rax,0x10
  0x48, 0x3d, 0x00, 0x08, 0x00, 0x00,        -- +044  cmp    rax,0x800
  0x0f, 0x84, 0x13, 0x01, 0x00, 0x00,        -- +04a  je     12ec63
  0xc5, 0xf9, 0x6f, 0x0c, 0x03,              -- +050  vmovdqa xmm1,XMMWORD PTR [rbx+rax*1]
  0xc4, 0xe2, 0x79, 0x59, 0x54, 0x03, 0x08,  -- +055  vpbroadcastq xmm2,QWORD PTR [rbx+rax*1+0x8]
  0xc5, 0xe9, 0xef, 0xd1,                    -- +05c  vpxor  xmm2,xmm2,xmm1
  0x31, 0xd2,                                -- +060  xor    edx,edx
  0xeb, 0x3a,                                -- +062  jmp    12eb9e
  0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, -- +064  data16 data16 cs nop WORD PTR [rax+rax*1+0x0]
  0x48, 0xff, 0xc2,                          -- +070  inc    rdx
  0x49, 0x89, 0xf1,                          -- +073  mov    r9,rsi
  0x49, 0x0f, 0xa4, 0xf9, 0x01,              -- +076  shld   r9,rdi,0x1
  0x49, 0x01, 0xe0,                          -- +07b  add    r8,rsp
  0x48, 0x01, 0xff,                          -- +07e  add    rdi,rdi
  0x48, 0xc1, 0xfe, 0x3f,                    -- +081  sar    rsi,0x3f
  0x81, 0xe6, 0x87, 0x00, 0x00, 0x00,        -- +085  and    esi,0x87
  0x48, 0x31, 0xfe,                          -- +08b  xor    rsi,rdi
  0x4d, 0x89, 0x48, 0x08,                    -- +08e  mov    QWORD PTR [r8+0x8],r9
  0x49, 0x89, 0x30,                          -- +092  mov    QWORD PTR [r8],rsi
  0x48, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00,  -- +095  cmp    rdx,0x80
  0x74, 0xa2,                                -- +09c  je     12eb40
  0x49, 0x89, 0xd0,                          -- +09e  mov    r8,rdx
  0x49, 0xc1, 0xe0, 0x04,                    -- +0a1  shl    r8,0x4
  0x4a, 0x8b, 0x3c, 0x04,                    -- +0a5  mov    rdi,QWORD PTR [rsp+r8*1]
  0x4a, 0x8b, 0x74, 0x04, 0x08,              -- +0a9  mov    rsi,QWORD PTR [rsp+r8*1+0x8]
  0x49, 0x89, 0xf9,                          -- +0ae  mov    r9,rdi
  0x49, 0x09, 0xf1,                          -- +0b1  or     r9,rsi
  0x74, 0xba,                                -- +0b4  je     12eb70
  0xc4, 0xc1, 0x79, 0x6f, 0x1c, 0x08,        -- +0b6  vmovdqa xmm3,XMMWORD PTR [r8+rcx*1]
  0xc4, 0xe3, 0x61, 0x44, 0xe1, 0x00,        -- +0bc  vpclmullqlqdq xmm4,xmm3,xmm1
  0xc4, 0xe3, 0x61, 0x44, 0xe9, 0x11,        -- +0c2  vpclmulhqhqdq xmm5,xmm3,xmm1
  0xc4, 0xc2, 0x79, 0x59, 0x74, 0x08, 0x08,  -- +0c8  vpbroadcastq xmm6,QWORD PTR [r8+rcx*1+0x8]
  0xc5, 0xc9, 0xef, 0xdb,                    -- +0cf  vpxor  xmm3,xmm6,xmm3
  0xc4, 0xe3, 0x61, 0x44, 0xda, 0x00,        -- +0d3  vpclmullqlqdq xmm3,xmm3,xmm2
  0xc4, 0xe3, 0x51, 0x44, 0xf0, 0x01,        -- +0d9  vpclmulhqlqdq xmm6,xmm5,xmm0
  0xc5, 0xe1, 0xef, 0xdc,                    -- +0df  vpxor  xmm3,xmm3,xmm4
  0xc5, 0xe1, 0xef, 0xdd,                    -- +0e3  vpxor  xmm3,xmm3,xmm5
  0xc5, 0xe1, 0xef, 0xde,                    -- +0e7  vpxor  xmm3,xmm3,xmm6
  0xc5, 0xf9, 0x70, 0xf3, 0xee,              -- +0eb  vpshufd xmm6,xmm3,0xee
  0xc5, 0xd1, 0xef, 0xee,                    -- +0f0  vpxor  xmm5,xmm5,xmm6
  0xc4, 0xe3, 0x51, 0x44, 0xe8, 0x00,        -- +0f4  vpclmullqlqdq xmm5,xmm5,xmm0
  0xc5, 0xe1, 0x73, 0xfb, 0x08,              -- +0fa  vpslldq xmm3,xmm3,0x8
  0xc5, 0xe1, 0xef, 0xdc,                    -- +0ff  vpxor  xmm3,xmm3,xmm4
  0xc5, 0xd1, 0xef, 0xdb,                    -- +103  vpxor  xmm3,xmm5,xmm3
  0xc4, 0xc3, 0xf9, 0x16, 0xd9, 0x01,        -- +107  vpextrq r9,xmm3,0x1
  0xc4, 0xc1, 0xf9, 0x7e, 0xda,              -- +10d  vmovq  r10,xmm3
  0x49, 0x89, 0xfb,                          -- +112  mov    r11,rdi
  0x49, 0x89, 0xf7,                          -- +115  mov    r15,rsi
  0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, -- +118  nop    DWORD PTR [rax+rax*1+0x0]
  0xf3, 0x4d, 0x0f, 0xbc, 0xe3,              -- +120  tzcnt  r12,r11
  0xf3, 0x4d, 0x0f, 0xbc, 0xef,              -- +125  tzcnt  r13,r15
  0x41, 0x83, 0xc5, 0x40,                    -- +12a  add    r13d,0x40
  0x4d, 0x85, 0xdb,                          -- +12e  test   r11,r11
  0x45, 0x0f, 0x45, 0xec,                    -- +131  cmovne r13d,r12d
  0x41, 0xc1, 0xe5, 0x04,                    -- +135  shl    r13d,0x4
  0x4f, 0x31, 0x14, 0x2e,                    -- +139  xor    QWORD PTR [r14+r13*1],r10
  0x4f, 0x31, 0x4c, 0x2e, 0x08,              -- +13d  xor    QWORD PTR [r14+r13*1+0x8],r9
  0x4d, 0x89, 0xdc,                          -- +142  mov    r12,r11
  0x49, 0x83, 0xc4, 0xff,                    -- +145  add    r12,0xffffffffffffffff
  0x4d, 0x89, 0xfd,                          -- +149  mov    r13,r15
  0x49, 0x83, 0xd5, 0xff,                    -- +14c  adc    r13,0xffffffffffffffff
  0x4d, 0x21, 0xe3,                          -- +150  and    r11,r12
  0x4d, 0x21, 0xef,                          -- +153  and    r15,r13
  0x4d, 0x89, 0xdc,                          -- +156  mov    r12,r11
  0x4d, 0x09, 0xfc,                          -- +159  or     r12,r15
  0x75, 0xc2,                                -- +15c  jne    12ec20
  0xe9, 0x0d, 0xff, 0xff, 0xff,              -- +15e  jmp    12eb70
  0x48, 0x81, 0xc4, 0x00, 0x08, 0x00, 0x00,  -- +163  add    rsp,0x800
  0x5b,                                      -- +16a  pop    rbx
  0x41, 0x5c,                                -- +16b  pop    r12
  0x41, 0x5d,                                -- +16d  pop    r13
  0x41, 0x5e,                                -- +16f  pop    r14
  0x41, 0x5f,                                -- +171  pop    r15
  0xc3]                                      -- +173  ret

def image : Image := ⟨false, code, [
  0, 2, 4, 6, 8, 9, 16, 19, 22, 25,
  30, 36, 38, 45, 50, 55, 57, 64, 68, 74,
  80, 85, 92, 96, 98, 100, 112, 115, 118, 123,
  126, 129, 133, 139, 142, 146, 149, 156, 158, 161,
  165, 169, 174, 177, 180, 182, 188, 194, 200, 207,
  211, 217, 223, 227, 231, 235, 240, 244, 250, 255,
  259, 263, 269, 274, 277, 280, 288, 293, 298, 302,
  305, 309, 313, 317, 322, 325, 329, 332, 336, 339,
  342, 345, 348, 350, 355, 362, 363, 365, 367, 369,
  371], []⟩

/-- Check each instruction length against the next boundary. The memory-indirect
call requires a separate two-access contract. The alignment bytes are skipped
by JMP. Neither range is counted as having upstream execution semantics. -/
def checkLayout (offsets : List Nat) : Bool :=
  (offsets.zip (offsets.tail ++ [code.length])).all fun (a,b) =>
    if a == 0x1e then b == 0x24 && (code.drop a).take 2 == [0xff, 0x15]
    else if a == 0x64 then b == 0x70 && (code.drop 0x62).take 2 == [0xeb, 0x3a]
    else match Machine.decode image a with
      | some (_, n) => a + n == b
      | none => false

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem layout : code.length = 372 ∧ image.labels.length = 91 ∧
    checkLayout image.labels = true := by decide +kernel

theorem update_bytes : (code.drop 0x73).take Hinoki.code.length = Hinoki.code := by
  decide +kernel

theorem accumulate_bytes : (code.drop 0x139).take Accumulate.image.bytes.length =
    Accumulate.image.bytes := by decide +kernel

end Hinoki.Kernel
