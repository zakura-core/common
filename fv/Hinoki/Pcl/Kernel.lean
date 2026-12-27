import Machine.Segment
import Machine.Indirect
import Hinoki.Bytes
import Hinoki.Pcl.Accumulate

/-! The linked x86-64 PCLMUL-only instance of trace_packing::accumulate_shifted.
Offsets are relative to the function. Comments are disassembly for readers.
The executable check supplies the actual bytes to Lean. -/
namespace Hinoki.Pcl.Kernel
open Isa Isa.Core

def code : List Byte := [
  0x41, 0x57,                                  -- +000  push   r15
  0x41, 0x56,                                  -- +002  push   r14
  0x41, 0x55,                                  -- +004  push   r13
  0x41, 0x54,                                  -- +006  push   r12
  0x53,                                        -- +008  push   rbx
  0x48, 0x81, 0xec, 0x00, 0x08, 0x00, 0x00,    -- +009  sub    rsp,0x800
  0x48, 0x89, 0xd3,                            -- +010  mov    rbx,rdx
  0x49, 0x89, 0xfe,                            -- +013  mov    r14,rdi
  0x48, 0x89, 0xe7,                            -- +016  mov    rdi,rsp
  0xba, 0x00, 0x08, 0x00, 0x00,                -- +019  mov    edx,0x800
  0xff, 0x15, 0x94, 0xca, 0x21, 0x00,          -- +01e  call   QWORD PTR [rip+0x21ca94]
  0x31, 0xc0,                                  -- +024  xor    eax,eax
  0x48, 0x8d, 0x0d, 0x63, 0xad, 0xf3, 0xff,    -- +026  lea    rcx,[rip+0xfffffffffff3ad63]
  0xba, 0x87, 0x00, 0x00, 0x00,                -- +02d  mov    edx,0x87
  0x66, 0x48, 0x0f, 0x6e, 0xc2,                -- +032  movq   xmm0,rdx
  0xeb, 0x17,                                  -- +037  jmp    +0x050
  0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,    -- +039  nop    DWORD PTR [rax+0x0]
  0x48, 0x83, 0xc0, 0x10,                      -- +040  add    rax,0x10
  0x48, 0x3d, 0x00, 0x08, 0x00, 0x00,          -- +044  cmp    rax,0x800
  0x0f, 0x84, 0x23, 0x01, 0x00, 0x00,          -- +04a  je     +0x173
  0x66, 0x0f, 0x6f, 0x0c, 0x03,                -- +050  movdqa xmm1,XMMWORD PTR [rbx+rax*1]
  0x66, 0x0f, 0x70, 0xd1, 0xee,                -- +055  pshufd xmm2,xmm1,0xee
  0x66, 0x0f, 0xef, 0xd1,                      -- +05a  pxor   xmm2,xmm1
  0x31, 0xd2,                                  -- +05e  xor    edx,edx
  0xeb, 0x3c,                                  -- +060  jmp    +0x09e
  0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,-- +062  data16 data16 data16 data16 cs nop WORD PTR [rax+rax*1+0x0]
  0x48, 0xff, 0xc2,                            -- +070  inc    rdx
  0x49, 0x89, 0xf1,                            -- +073  mov    r9,rsi
  0x49, 0x0f, 0xa4, 0xf9, 0x01,                -- +076  shld   r9,rdi,0x1
  0x49, 0x01, 0xe0,                            -- +07b  add    r8,rsp
  0x48, 0x01, 0xff,                            -- +07e  add    rdi,rdi
  0x48, 0xc1, 0xfe, 0x3f,                      -- +081  sar    rsi,0x3f
  0x81, 0xe6, 0x87, 0x00, 0x00, 0x00,          -- +085  and    esi,0x87
  0x48, 0x31, 0xfe,                            -- +08b  xor    rsi,rdi
  0x4d, 0x89, 0x48, 0x08,                      -- +08e  mov    QWORD PTR [r8+0x8],r9
  0x49, 0x89, 0x30,                            -- +092  mov    QWORD PTR [r8],rsi
  0x48, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00,    -- +095  cmp    rdx,0x80
  0x74, 0xa2,                                  -- +09c  je     +0x040
  0x49, 0x89, 0xd0,                            -- +09e  mov    r8,rdx
  0x49, 0xc1, 0xe0, 0x04,                      -- +0a1  shl    r8,0x4
  0x4a, 0x8b, 0x3c, 0x04,                      -- +0a5  mov    rdi,QWORD PTR [rsp+r8*1]
  0x4a, 0x8b, 0x74, 0x04, 0x08,                -- +0a9  mov    rsi,QWORD PTR [rsp+r8*1+0x8]
  0x49, 0x89, 0xf9,                            -- +0ae  mov    r9,rdi
  0x49, 0x09, 0xf1,                            -- +0b1  or     r9,rsi
  0x74, 0xba,                                  -- +0b4  je     +0x070
  0x66, 0x41, 0x0f, 0x6f, 0x1c, 0x08,          -- +0b6  movdqa xmm3,XMMWORD PTR [r8+rcx*1]
  0x66, 0x0f, 0x6f, 0xe3,                      -- +0bc  movdqa xmm4,xmm3
  0x66, 0x0f, 0x70, 0xeb, 0xee,                -- +0c0  pshufd xmm5,xmm3,0xee
  0x66, 0x0f, 0xef, 0xeb,                      -- +0c5  pxor   xmm5,xmm3
  0x66, 0x0f, 0x3a, 0x44, 0xd9, 0x00,          -- +0c9  pclmullqlqdq xmm3,xmm1
  0x66, 0x0f, 0x3a, 0x44, 0xe1, 0x11,          -- +0cf  pclmulhqhqdq xmm4,xmm1
  0x66, 0x0f, 0x3a, 0x44, 0xea, 0x00,          -- +0d5  pclmullqlqdq xmm5,xmm2
  0x66, 0x0f, 0x6f, 0xf4,                      -- +0db  movdqa xmm6,xmm4
  0x66, 0x0f, 0x3a, 0x44, 0xf0, 0x01,          -- +0df  pclmulhqlqdq xmm6,xmm0
  0x66, 0x0f, 0xef, 0xeb,                      -- +0e5  pxor   xmm5,xmm3
  0x66, 0x0f, 0xef, 0xec,                      -- +0e9  pxor   xmm5,xmm4
  0x66, 0x0f, 0xef, 0xee,                      -- +0ed  pxor   xmm5,xmm6
  0x66, 0x0f, 0x70, 0xf5, 0xee,                -- +0f1  pshufd xmm6,xmm5,0xee
  0x66, 0x0f, 0xef, 0xf4,                      -- +0f6  pxor   xmm6,xmm4
  0x66, 0x0f, 0x3a, 0x44, 0xf0, 0x00,          -- +0fa  pclmullqlqdq xmm6,xmm0
  0x66, 0x0f, 0x73, 0xfd, 0x08,                -- +100  pslldq xmm5,0x8
  0x66, 0x0f, 0xef, 0xeb,                      -- +105  pxor   xmm5,xmm3
  0x66, 0x0f, 0xef, 0xee,                      -- +109  pxor   xmm5,xmm6
  0x66, 0x49, 0x0f, 0x7e, 0xe9,                -- +10d  movq   r9,xmm5
  0x66, 0x0f, 0x70, 0xdd, 0xee,                -- +112  pshufd xmm3,xmm5,0xee
  0x66, 0x49, 0x0f, 0x7e, 0xda,                -- +117  movq   r10,xmm3
  0x49, 0x89, 0xfb,                            -- +11c  mov    r11,rdi
  0x49, 0x89, 0xf7,                            -- +11f  mov    r15,rsi
  0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,-- +122  data16 data16 data16 data16 cs nop WORD PTR [rax+rax*1+0x0]
  0xf3, 0x4d, 0x0f, 0xbc, 0xe3,                -- +130  tzcnt  r12,r11
  0xf3, 0x4d, 0x0f, 0xbc, 0xef,                -- +135  tzcnt  r13,r15
  0x41, 0x83, 0xc5, 0x40,                      -- +13a  add    r13d,0x40
  0x4d, 0x85, 0xdb,                            -- +13e  test   r11,r11
  0x45, 0x0f, 0x45, 0xec,                      -- +141  cmovne r13d,r12d
  0x41, 0xc1, 0xe5, 0x04,                      -- +145  shl    r13d,0x4
  0x4f, 0x31, 0x0c, 0x2e,                      -- +149  xor    QWORD PTR [r14+r13*1],r9
  0x4f, 0x31, 0x54, 0x2e, 0x08,                -- +14d  xor    QWORD PTR [r14+r13*1+0x8],r10
  0x4d, 0x89, 0xdc,                            -- +152  mov    r12,r11
  0x49, 0x83, 0xc4, 0xff,                      -- +155  add    r12,0xffffffffffffffff
  0x4d, 0x89, 0xfd,                            -- +159  mov    r13,r15
  0x49, 0x83, 0xd5, 0xff,                      -- +15c  adc    r13,0xffffffffffffffff
  0x4d, 0x21, 0xe3,                            -- +160  and    r11,r12
  0x4d, 0x21, 0xef,                            -- +163  and    r15,r13
  0x4d, 0x89, 0xdc,                            -- +166  mov    r12,r11
  0x4d, 0x09, 0xfc,                            -- +169  or     r12,r15
  0x75, 0xc2,                                  -- +16c  jne    +0x130
  0xe9, 0xfd, 0xfe, 0xff, 0xff,                -- +16e  jmp    +0x070
  0x48, 0x81, 0xc4, 0x00, 0x08, 0x00, 0x00,    -- +173  add    rsp,0x800
  0x5b,                                        -- +17a  pop    rbx
  0x41, 0x5c,                                  -- +17b  pop    r12
  0x41, 0x5d,                                  -- +17d  pop    r13
  0x41, 0x5e,                                  -- +17f  pop    r14
  0x41, 0x5f,                                  -- +181  pop    r15
  0xc3]                                        -- +183  ret

def image : Image := ⟨false, code, [
  0, 2, 4, 6, 8, 9, 16, 19, 22, 25,
  30, 36, 38, 45, 50, 55, 57, 64, 68, 74,
  80, 85, 90, 94, 96, 98, 112, 115, 118, 123,
  126, 129, 133, 139, 142, 146, 149, 156, 158, 161,
  165, 169, 174, 177, 180, 182, 188, 192, 197, 201,
  207, 213, 219, 223, 229, 233, 237, 241, 246, 250,
  256, 261, 265, 269, 274, 279, 284, 287, 290, 304,
  309, 314, 318, 321, 325, 329, 333, 338, 341, 345,
  348, 352, 355, 358, 361, 364, 366, 371, 378, 379,
  381, 383, 385, 387], []⟩

/-- Check lengths against the next boundary. CALL uses the two-access
interpreter. Decode even the padding skipped by JMP. -/
def checkLayout (offsets : List Nat) : Bool :=
  (offsets.zip (offsets.tail ++ [code.length])).all fun (a,b) =>
    if a == 0x1e then b == 0x24 && Machine.Indirect.displacement (code.drop a) == some 0x21ca94
    else match Machine.decode image a with
      | some (_, n) => a + n == b
      | none => false

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem layout : code.length = 388 ∧ image.labels.length = 94 ∧
    checkLayout image.labels = true := by decide +kernel

theorem update_bytes : (code.drop 0x73).take Hinoki.code.length = Hinoki.code := by
  decide +kernel

theorem accumulate_bytes : (code.drop 0x149).take Accumulate.image.bytes.length =
    Accumulate.image.bytes := by decide +kernel

end Hinoki.Pcl.Kernel
