# One instruction for inspection only. There is no return or exit.
.text
.global pclmul
.type pclmul, @function
pclmul:
    pclmulqdq $0, %xmm1, %xmm3
.size pclmul, .-pclmul
.section .note.GNU-stack,"",@progbits
