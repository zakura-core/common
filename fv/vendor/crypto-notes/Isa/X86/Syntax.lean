/-! # Mnemonics of x86-64 -/
namespace Isa.X86

/-- Condition codes (parity is not modelled). -/
inductive CC where
  | o | no | b | ae | e | ne | be | a | s | ns | l | ge | le | g
  deriving DecidableEq, Repr, Inhabited

/-- Instructions on general registers, and control. -/
inductive SMn where
  | nop | ud
  | lfence                 -- no effect in the model; strict states the order of fences
  | fwait                  -- no effect: no x87 exception is taken to be pending
  | mov | movzx | movsx | movbe | lea | xchg | bswap | cqo | cdq
  | add | adc | sub | sbb | cmp | neg | inc | dec | adcx | adox
  | and | or | xor | not | test | andn
  | mul | imul | mulx | div
  | shl | shr | sar | rol | ror | rcl | rcr | shld | shrd | shlx | shrx | sarx | rorx
  | bzhi | blsi | blsr | blsmsk | pdep | pext | lzcnt | tzcnt | popcnt | bt | bts | btr | btc
  | clc | stc | cmc
  | repStosq   -- its operand is its own address
  | push | pop | leave | call | ret | jmp
  | jcc (c : CC) | cmov (c : CC) | set (c : CC)
  deriving DecidableEq, Repr, Inhabited

/-- Instructions on vector and mask registers. -/
inductive VMn where
  | kandb | kandw | kandd | kandq | kandnb | kandnw | kandnd | kandnq | korb | korw | kord | korq | kxorb | kxorw | kxord | kxorq | kxnorb | kxnorw | kxnord | kxnorq | knotb | knotw | knotd | knotq | kmovb | kmovw | kmovd | kmovq | kshiftlb | kshiftlw | kshiftld | kshiftlq | kshiftrb | kshiftrw | kshiftrd | kshiftrq | kortestb | kortestw | kortestd | kortestq
  | movdqa | movdqu | movaps | movups | movq | movd | pxor | pand | pandn | por | xorps
  | prefetcht0 | prefetcht1 | prefetcht2 | prefetchnta | prefetchw
  | vzeroupper | vzeroall | ldmxcsr | stmxcsr | vldmxcsr | vstmxcsr
  | vmovdqa | vmovdqa32 | vmovdqa64 | vmovdqu | vmovdqu8 | vmovdqu16 | vmovdqu32 | vmovdqu64 | vmovapd | vmovaps | vmovupd | vmovups
  | vmovq | vmovd | vmovsd | vmovhps | vmovhpd | vmovlps | vmovlpd | vmovhlps | vmovlhps | vmovddup | vmovshdup | vmovsldup
  | vpinsrb | vpinsrw | vpinsrd | vpinsrq | vpextrb | vpextrw | vpextrd | vpextrq
  | vpbroadcastb | vpbroadcastw | vpbroadcastd | vpbroadcastq | vbroadcastsd | vbroadcastss
  | vbroadcasti128 | vbroadcastf128 | vbroadcasti32x4 | vbroadcastf32x4 | vbroadcasti64x2 | vbroadcastf64x2 | vbroadcasti64x4 | vbroadcastf64x4
  | vinserti128 | vinsertf128 | vinserti32x4 | vinsertf32x4 | vinserti64x2 | vinsertf64x2 | vinserti64x4 | vinsertf64x4
  | vextracti128 | vextractf128 | vextracti32x4 | vextractf32x4 | vextracti64x2 | vextractf64x2 | vextracti64x4 | vextractf64x4
  | vpaddb | vpaddw | vpaddd | vpaddq | vpsubb | vpsubw | vpsubd | vpsubq | vpaddusb | vpsubusb | vpminub | vpmaxub | vpminud | vpminuq | vpmaxud | vpmaxuq | vpminsd | vpminsq | vpmaxsd | vpmaxsq | vpackuswb | vpackusdw | vpacksswb | vpsignb | vpsignw | vpsignd | vpabsb | vpabsd | vpabsq | vpmaxsw
  | vpmuludq | vpmuldq | vpmullq | vpmulld | vpmadd52luq | vpmadd52huq
  | vpand | vpandd | vpandq | vpandn | vpandnd | vpandnq | vpor | vpord | vporq | vpxor | vpxord | vpxorq | vandpd | vandnpd | vorpd | vxorpd | vandps | vandnps | vorps | vxorps | vpternlogd | vpternlogq
  | vpsllw | vpslld | vpsllq | vpsrlw | vpsrld | vpsrlq | vpsraw | vpsrad | vpsraq | vpsllvd | vpsllvq | vpsrlvd | vpsrlvq | vpsravd | vpsravq | vprolq | vprorq | vprolvq | vprorvq | vpshldq | vpshrdq | vpshldvq | vpshrdvq | vpslldq | vpsrldq
  | vpcmpeqb | vpcmpeqw | vpcmpeqd | vpcmpeqq | vpcmpgtb | vpcmpgtw | vpcmpgtd | vpcmpgtq | vpcmpb | vpcmpw | vpcmpd | vpcmpq | vpcmpub | vpcmpuw | vpcmpud | vpcmpuq
  | vptestmb | vptestmw | vptestmd | vptestmq | vptestnmb | vptestnmw | vptestnmd | vptestnmq | vptest | vtestpd | vtestps
  | vpmovb2m | vpmovw2m | vpmovd2m | vpmovq2m | vpmovm2b | vpmovm2w | vpmovm2d | vpmovm2q | vpmovmskb | vmovmskpd | vmovmskps
  | vpmovzxbw | vpmovzxbd | vpmovzxbq | vpmovzxwd | vpmovzxwq | vpmovzxdq | vpmovsxbw | vpmovsxbd | vpmovsxbq | vpmovsxwd | vpmovsxwq | vpmovsxdq
  | vpblendd | vpblendw | vblendpd | vblendps | vpblendvb | vblendvpd | vblendvps | vpblendmb | vpblendmw | vpblendmd | vpblendmq | vblendmpd | vblendmps
  | vpunpcklbw | vpunpckhbw | vpunpcklwd | vpunpckhwd | vpunpckldq | vpunpckhdq | vpunpcklqdq | vpunpckhqdq | vunpcklpd | vunpckhpd | vunpcklps | vunpckhps
  | vpshufb | vpshufd | vshufpd | vshufps | vpermilpd | vpermilps | vpalignr | valignd | valignq | vperm2i128 | vperm2f128 | vshufi64x2 | vshuff64x2 | vshufi32x4 | vshuff32x4
  | vpermb | vpermw | vpermd | vpermq | vpermps | vpermpd | vpermi2b | vpermi2w | vpermi2d | vpermi2q | vpermi2ps | vpermi2pd | vpermt2b | vpermt2w | vpermt2d | vpermt2q | vpermt2ps | vpermt2pd | vpmultishiftqb | vpexpandq | vgf2p8affineqb
  | vaddpd | vsubpd | vmulpd | vaddsd | vsubsd | vmulsd | vreducepd | vcvtqq2pd | vcvtpd2qq
  | vfmadd132pd | vfmadd213pd | vfmadd231pd | vfmsub132pd | vfmsub213pd | vfmsub231pd | vfnmadd132pd | vfnmadd213pd | vfnmadd231pd | vfnmsub132pd | vfnmsub213pd | vfnmsub231pd
  | vfmadd132sd | vfmadd213sd | vfmadd231sd | vfmsub132sd | vfmsub213sd | vfmsub231sd | vfnmadd132sd | vfnmadd213sd | vfnmadd231sd | vfnmsub132sd | vfnmsub213sd | vfnmsub231sd
  | vpmullw | vpmulhw | vpmulhuw | vpmulhrsw | vpmaddwd | vpmaddubsw | vpdpwssd
  | vpackssdw | vpabsw | vpminuw | vpmaxuw
  | vpsrlvw | vprold
  | vpcompressb | vpcompressw | vpcompressd
  | kunpckbw | kunpckwd | kunpckdq
  | vpmovdw
  | vaesenc | vaesenclast | vaesdec | vaesdeclast | vaesimc | vpclmulqdq
  | aesenc | aesenclast | aesdec | aesdeclast | aesimc | pclmulqdq
  | paddb | paddw | paddd | paddq | psubb | psubw | psubd | psubq | pmullw
  | psllw | pslld | psllq | psrlw | psrld | psrlq | pshufd | punpcklqdq | punpckhqdq
  | pslldq | movsd  -- local legacy SSE2 register forms
  deriving DecidableEq, Repr, Inhabited

/-- Pseudo-mnemonics of the assemblers: the instruction and the immediate they stand for. -/
def VMn.alias : String → Option (VMn × List Nat)
  | "vpcmpequb" => some (.vpcmpub, [0])
  | "vpcmpequw" => some (.vpcmpuw, [0])
  | "vpcmpequd" => some (.vpcmpud, [0])
  | "vpcmpequq" => some (.vpcmpuq, [0])
  | "vpcmpltb" => some (.vpcmpb, [1])
  | "vpcmpltw" => some (.vpcmpw, [1])
  | "vpcmpltd" => some (.vpcmpd, [1])
  | "vpcmpltq" => some (.vpcmpq, [1])
  | "vpcmpltub" => some (.vpcmpub, [1])
  | "vpcmpltuw" => some (.vpcmpuw, [1])
  | "vpcmpltud" => some (.vpcmpud, [1])
  | "vpcmpltuq" => some (.vpcmpuq, [1])
  | "vpcmpleb" => some (.vpcmpb, [2])
  | "vpcmplew" => some (.vpcmpw, [2])
  | "vpcmpled" => some (.vpcmpd, [2])
  | "vpcmpleq" => some (.vpcmpq, [2])
  | "vpcmpleub" => some (.vpcmpub, [2])
  | "vpcmpleuw" => some (.vpcmpuw, [2])
  | "vpcmpleud" => some (.vpcmpud, [2])
  | "vpcmpleuq" => some (.vpcmpuq, [2])
  | "vpcmpneqb" => some (.vpcmpb, [4])
  | "vpcmpneqw" => some (.vpcmpw, [4])
  | "vpcmpneqd" => some (.vpcmpd, [4])
  | "vpcmpneqq" => some (.vpcmpq, [4])
  | "vpcmpnequb" => some (.vpcmpub, [4])
  | "vpcmpnequw" => some (.vpcmpuw, [4])
  | "vpcmpnequd" => some (.vpcmpud, [4])
  | "vpcmpnequq" => some (.vpcmpuq, [4])
  | "vpcmpnltb" => some (.vpcmpb, [5])
  | "vpcmpnltw" => some (.vpcmpw, [5])
  | "vpcmpnltd" => some (.vpcmpd, [5])
  | "vpcmpnltq" => some (.vpcmpq, [5])
  | "vpcmpnltub" => some (.vpcmpub, [5])
  | "vpcmpnltuw" => some (.vpcmpuw, [5])
  | "vpcmpnltud" => some (.vpcmpud, [5])
  | "vpcmpnltuq" => some (.vpcmpuq, [5])
  | "vpcmpnleb" => some (.vpcmpb, [6])
  | "vpcmpnlew" => some (.vpcmpw, [6])
  | "vpcmpnled" => some (.vpcmpd, [6])
  | "vpcmpnleq" => some (.vpcmpq, [6])
  | "vpcmpnleub" => some (.vpcmpub, [6])
  | "vpcmpnleuw" => some (.vpcmpuw, [6])
  | "vpcmpnleud" => some (.vpcmpud, [6])
  | "vpcmpnleuq" => some (.vpcmpuq, [6])
  | _ => none

end Isa.X86
