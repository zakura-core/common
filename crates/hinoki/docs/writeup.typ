// How Hinoki Works.
//
// Sections 1 to 4 describe the basic protocol, with the variations of the
// implementation as Remarks. Sections 5 and 6 and the bibliography keep the
// content of crates/hinoki/docs/whitepaper.pdf.

#import "@preview/cetz:0.3.4"
#import "@preview/fletcher:0.5.8" as fletcher: diagram, node, edge

#let darkblue = luma(55)  // highlight strokes in figures
// Masks and everything that exists only because of them.
#let maskred = rgb("#c62828")
// Fills that mark the algebraic structure a claim lives in.
#let fp-fill = rgb("#fdebd3")
#let zq-fill = rgb("#e2f0dc")
#let fb-fill = rgb("#dde8f7")
#let ink = luma(25)

// Version markers of the whitepaper. They no longer change the text.
#let dec14(body) = body
#let dec28(body) = body
// Masks, and the messages that exist only because of them.
#let mask(body) = text(fill: maskred, body)

#let bib = (
  beaver: ("Bea92", [D. Beaver, "Efficient Multiparty Protocols Using Circuit Randomization," in _CRYPTO '91_, Springer, 1992, pp. 420–432.]),
  beep: ("BG26", [R. Bloemen and A. Garreta, "BEEP: IOPPs from List Decoding with Better Elimination of Pretenders," Cryptology ePrint Archive, Paper 2026/2930, 2026.]),
  bitz: ("BGK+26", [R. Bloemen, A. Garreta, M. Kostrzewa, S. Londhe, L. Soukhanov, and J. Wu, "BitZ: proofs and commitments in arbitrary rings through binary fields," Cryptology ePrint Archive, Paper 2026/2141, 2026.]),
  hinoki: ("Der26", [T. Derei and contributors, "Hinoki," protocol description and implementation, 2026.]),
  dp24: ("DP24", [B. E. Diamond and J. Posen, "Polylogarithmic Proofs for Multilinears over Binary Towers," Cryptology ePrint Archive, Paper 2024/504, 2024.]),
  stw23: ("STW23", [S. Setty, J. Thaler, and R. Wahby, "Customizable constraint systems for succinct arguments," Cryptology ePrint Archive, Paper 2023/552, 2023.]),
  spdz: ("DPS+12", [I. Damgård, V. Pastro, N. P. Smart, and S. Zakarias, "Multiparty Computation from Somewhat Homomorphic Encryption," in _CRYPTO 2012_, Springer, 2012, pp. 643–662.]),
  fs26: ("FS26", [M. Frigo and abhi shelat, "Sumcheck bit packing," Cryptology ePrint Archive, Paper 2026/2770, 2026.]),
  na25: ("NA25", [A. Novakovic and G. Angeris, "Ligerito: A Small and Concretely Fast Polynomial Commitment Scheme," Cryptology ePrint Archive, Paper 2025/1187, 2025.]),
)
#let bib-order = ("beaver", "beep", "bitz", "hinoki", "dp24", "spdz", "fs26", "na25", "stw23")
// Citations are green, so that they stand apart from the black text and the red masks.
#let citegreen = rgb("#2e7d32")
#let c(k) = link(label("bib-" + k), text(fill: citegreen)[\[#bib.at(k).at(0)\]])

#set document(title: [How Hinoki Works])
#set page(paper: "us-letter", margin: 1in, numbering: "1")
#set text(size: 12pt, lang: "en")
#set par(justify: true)
#set heading(numbering: "1.1")
#show heading: set block(above: 1.6em, below: 0.9em)
#set math.equation(numbering: "(1)")
// A floating figure records its location where its source is, not where it lands, so a
// reference to it would jump to the wrong page. Each caption leaves an anchor where the figure
// is actually drawn, and references to figures link to the top of that page.
#let fig-key(kind, number) = ("figure", repr(kind), number)
#let fig-anchor(cap) = [#metadata(fig-key(cap.kind, cap.counter.get()))<fig-anchor>]
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(el.location(), numbering("(1)", ..counter(math.equation).at(el.location())))
  } else if el != none and el.func() == figure and el.caption != none {
    let number = el.counter.at(el.location())
    let found = query(<fig-anchor>).filter(m => m.value == fig-key(el.kind, number))
    if found.len() == 0 { it } else {
      // Jump to the top of the page that holds the figure, so all of it is in view.
      let page = found.first().location().page()
      link((page: page, x: 0pt, y: 0pt), [#el.supplement~#numbering(el.numbering, ..number)])
    }
  } else { it }
}
#set table(stroke: none)
#show table: set par(justify: false)
#show table.cell: set align(top)
#set figure(placement: auto)
#show figure: set block(breakable: false, above: 1.6em, below: 1.6em)
#show figure.caption: it => { fig-anchor(it); align(left, it) }
#show figure.caption: set text(size: 10.5pt)
#show figure.caption: set par(justify: true)

#let vb(x) = math.bold(math.upright(x))
#let ip(a, b) = $chevron.l #a, #b chevron.r$
#let eq = math.op(math.sans("eq"))
#let MLE = math.op(math.sans("MLE"))
#let Tr = math.op(math.sans("Tr"))
#let Enc = math.sans("Enc")
#let Pack = math.sans("Pack")
#let bits = math.op(math.sans("bits"))
// The three affine forms of a gate, named as in the code.
#let glin = math.sans("lin")
#let gleft = math.sans("left")
#let gright = math.sans("right")
#let Hin = $cal(R)_sans("Hin")$
#let F = $bb(F)$
#let Fq2 = $bb(F)_(q^2)$
#let Z = $bb(Z)$
#let Fb = $bb(F)_(2^128)$
#let unnumbered(body) = math.equation(block: true, numbering: none, body)
#let para(title) = [*#title*]
#let small(body) = text(size: 9.5pt, body)
#let tiny(body) = text(size: 8.5pt, body)

// A variation that the implementation adds to the basic protocol.
#let pr(n) = link("https://github.com/zakura-core/common/pull/" + str(n))[\##n]
#let remark(title, body) = figure(kind: "remark", supplement: [Remark], numbering: "1", placement: none, [*(#title).* #body])
#show figure.where(kind: "remark"): it => block(
  width: 100%,
  breakable: false,
  inset: (x: 7pt, y: 5pt),
  fill: rgb("#f6f3ea"),
  stroke: (left: 1.5pt + rgb("#b08d3c")),
  {
    set align(left)
    set text(size: 11pt)
    [*Remark #it.counter.display(it.numbering)* #it.body]
  },
)

#let definition(number, name, body) = [
  #v(0.3em)
  *Definition #number* (#name). #body
]

// A box around a claim, filled by the structure it lives in.
#let claim(fill, body) = box(fill: fill, inset: (x: 6pt, y: 4.5pt), radius: 2pt, stroke: 0.4pt + luma(140), body)

// A small "in BitZ / BEEP" note at the end of a step.
#let maps-to(body) = block(
  width: 100%,
  inset: (x: 6pt, y: 4pt),
  stroke: (left: 1.5pt + luma(150)),
  text(size: 11pt)[#body],
)

#align(center)[
  #v(4em)
  #text(size: 18pt)[How Hinoki Works]
  #v(1.5em)
  30 December 2026
  #v(1.5em)
]

#align(center)[*Abstract*]
#pad(x: 2.5em)[
  Hinoki #c("hinoki") is a hash-based proof system for Halo 2 circuits over the Pallas base field.
  It is built on BitZ #c("bitz") and BEEP #c("beep"). The prover commits to a vector of bits. The
  relation has polynomial equations modulo a 255-bit prime and gates over $bb(F)_2$, both on these
  bits. We define this relation, show how a Halo 2 circuit compiles into it, and describe the
  protocol as a chain of reductions, each of which replaces a claim on the bits by a simpler one.
  #dec28[We report circuit parameters and measurements for Ironwood JoinSplits.] This note
  describes the code at commit
  #link("https://github.com/zakura-core/common/commit/f37e940a06c8302bd59ab82d76bcb7754d7cf0dc")[`f37e940a`]
  of `zakura-core/common` (28 December 2026).
]

#v(0.6em)
#block(
  width: 100%,
  stroke: 0.5pt + luma(140),
  radius: 2pt,
  inset: 7pt,
  text(size: 10pt)[
    *About this note.* An AI model wrote this note, at the author's request, from the code and
    the writeups of #c("hinoki"). Sections 1 to 4 describe the basic protocol and list the
    changes made by the implementation as Remarks. Sections 5 and 6 describe the deployed keys,
    which use several of these changes. #mask[Red] marks masks and the messages that exist only
    because of them.
  ],
)

= Introduction
Hinoki #c("hinoki") is a hash-based prover backend for Halo 2. It is part of the work to make the
shielded protocol of Zcash secure against quantum computers. Halo 2 circuits are defined over the
Pallas base field $bb(F)_p$, where $p$ is a 255-bit prime. Many of them compute hash functions,
which operate on bits. Hinoki therefore follows the BitZ approach #c("bitz"): the prover commits
to the witness as a vector of bits, and the protocol proves every constraint on these bits. A
constraint over $bb(F)_p$ reads groups of bits as integers. A constraint over $bb(F)_2$ reads
single bits. One commitment serves both kinds.

We follow the implementation in #c("hinoki"). @sec-relation defines the relation that Hinoki
proves and shows how a Halo 2 circuit compiles into it. @sec-protocol describes the protocol in
seven steps and names the construction of BitZ or BEEP that each step uses.
@sec-masking adds the masks that make the proof zero-knowledge. We draw them in #mask[red]
throughout.

Sections 2 to 4 describe the _basic_ protocol, the most direct instantiation of BitZ and BEEP. The
implementation changes it in small ways, mostly to make proofs shorter. Each change is a Remark
next to the step it modifies, and a table at the start of @sec-protocol lists them with the
pull requests that made them.
Sections #ref(<sec-instantiation>, supplement: none) and
#ref(<sec-measurements>, supplement: none) compare the signed Recovery and Bonsai payment circuits
and give measurements for two payment sizes.

#para[Roadmap.] The protocol is a chain of claims (@fig-roadmap). Each arrow is an
interactive reduction. The prover and the verifier exchange messages, and the result is a new
claim. If the claim above an arrow is true, the claim below it is true. If the claim above is
false, the claim below is also false, except with small probability. The verifier accepts only if
the last claim holds.

The chain passes through three kinds of arithmetic:
- The circuit lives in $bb(F)_p$.
- The bridge into bits uses the integers $bb(Z)$ and the small field $#Fq2$. Its elements are small
  enough to serve as exponents of a generator of $#Fb^*$.
- Everything that touches the commitment happens in $#Fb$.
The chain ends with one inner product on the committed vector. BEEP checks it against the Merkle
root of Step 1.

#figure(
  {
    set text(size: 9pt)
    let lbl(body) = text(size: 8pt, body)
    let ml(body) = text(size: 8pt, fill: maskred, body)
    let side(body, m) = [#lbl(body) \ #ml(m)]
    diagram(
      spacing: (7mm, 9.5mm),
      node-stroke: 0.45pt + luma(120),
      node-inset: 6.5pt,
      node-corner-radius: 2pt,
      edge-stroke: 0.6pt,
      mark-scale: 70%,
      node((0, 0), [Halo 2 circuit over $bb(F)_p$ #h(0.2em) + #h(0.2em) binary circuit], name: <halo2>),
      node((2, 0), [*Step 1.* commit $f_0 = #Enc _(cal(C)_0)(vb(M))$ \ root $R_0$, #h(0.2em) binding evaluations \ #ml[masked: commit to $tilde(vb(M))$]], name: <commit>, fill: fb-fill),
      node((0, 1), [equations over $bb(F)_p$ on $pi_p (vb(f))$], name: <eqs>, fill: fp-fill),
      node((2, 1.6), [binary gates over $bb(F)_2$ \ bit equalities $E$], name: <gates>, fill: fb-fill),
      node((0, 2), [$ip(vb(W), pi_p (vb(f))) = c$ #h(0.3em) @eq-pallas], name: <lin>, fill: fp-fill),
      node((0, 3), [$L_0, ..., L_24 in bb(Z)$ #h(0.3em) @eq-limbs], name: <limbs>, fill: zq-fill),
      node((0, 4), [$eta dot MLE[pi_q (vb(b)^A)](vb(r)) = y$ #h(0.3em) @eq-fp64], name: <fp64>, fill: zq-fill),
      node((0, 5), [column folds $mu_(j, c)$ @eq-folds, #h(0.2em) products @eq-exponent], name: <folds>, fill: fb-fill),
      node((0, 6), [$ip(vb(z), pi_2 (vb(b))) = c'$ #h(0.3em) @eq-binary], name: <gkr>, fill: fb-fill),
      node((2, 6), [$ip(vb(z)_"bin", pi_2 (vb(b))) = c_"bin"$], name: <bin>, fill: fb-fill),
      node((1, 7), [$ip(vb(z) + beta vb(z)_"bin", pi_2 (vb(b))) = c' + beta c_"bin"$ #h(0.3em) (form @eq-binary)], name: <batch>, fill: fb-fill),
      node((1, 8), [$eta' dot MLE[pi_2 (vb(b))](vb(r)') = y'$], name: <mle>, fill: fb-fill),
      node((1, 9), [$ip(vb(v), vb(M)) = t$ #h(0.3em) @eq-packed], name: <packed>, fill: fb-fill),
      node((1, 10), [*accept* or *reject*], name: <beep>),
      edge(<halo2>, <eqs>, "-|>", lbl[preprocessing (§2.3)], label-side: left, label-anchor: "west", label-sep: 4pt),
      edge(<halo2>, (2, 0.8), <gates>, "-|>", lbl[preprocessing], label-side: left, label-pos: 0.3),
      edge(<eqs>, <lin>, "-|>", side[*2*: sumcheck over $bb(F)_p$][masked rounds, Beaver triples], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<lin>, <limbs>, "-|>", side[*3*: 20-bit digits][$tilde(L)_k = L_k xor P_k$, quotient, 3 primes], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<limbs>, <fp64>, "-|>", side[*3*: bit sumcheck over $#Fq2$][masked rounds], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<fp64>, <folds>, "-|>", side[*4*: integer column folds][$tilde(mu)_(j, c) = mu_(j, c) xor P_(j, c)$], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<folds>, <gkr>, "-|>", side[*4*: GKR over $#Fb$][masked layers, sacrifices], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<gates>, <bin>, "-|>", side[*5*: gate sumcheck over $#Fb$][masked rounds, sacrifices], label-side: right, label-anchor: "east", label-sep: 6pt),
      edge(<gkr>, <batch>, "-|>"),
      edge(<bin>, <batch>, "-|>", lbl[random $beta$], label-side: left),
      edge(<batch>, <mle>, "-|>", side[*6*: opening sumcheck][masked rounds], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<mle>, <packed>, "-|>", side[*6*: ring switch (trace packing)][seeds $Y_k$, blind $r$], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<packed>, <beep>, "-|>", lbl[*7*: BEEP opening against $R_0$], label-side: left, label-anchor: "west", label-sep: 6pt),
      edge(<commit>, "r", (rel: (0, 10)), <beep>, "--|>", lbl[$R_0$, $e_1$, $e_2$], label-pos: 0.5, label-side: left),
    )
    v(0.3em)
    set text(size: 8.5pt)
    box(claim(fp-fill)[$bb(F)_p$]) + h(0.5em) + box(claim(zq-fill)[$bb(Z)$ and $#Fq2$]) + h(0.5em) + box(claim(fb-fill)[$#Fb$]) + h(1em) + mask[red: masking (@sec-masking)]
  },
  caption: [The protocol as a chain of claims, from the compiled relation down to one inner
    product on the committed vector. Bold digits are step numbers. The fill of a box shows where
    the claim lives. The commitment of Step 1 precedes every challenge, and its root and binding
    evaluations are used only by BEEP in Step 7.],
) <fig-roadmap>

#para[How Hinoki uses BitZ and BEEP.] Hinoki uses the two papers as separate modules. BitZ
reduces a linear claim on committed bits to a linear claim on their packed form $vb(M)$, in which
each element of $#Fb$ holds 128 bits. BitZ does not fix how this last claim is checked against
the commitment: any proximity test for the code will do. BEEP is the test that Hinoki uses. So
Steps 3 to 6 come from BitZ, and Step 7 is BEEP. Steps 2 and 5 are Hinoki's own reductions, for
the equations over $bb(F)_p$ and the gates over $bb(F)_2$.

Two things cross the boundaries between steps. First, Step 1 produces the commitment and two
binding evaluations before any challenge, but only Step 7 uses them. Second, Step 1 commits to
the masks of @sec-masking together with the witness. Every step uses the masks, and Step 7 opens
them together with the witness. @sec-protocol lists, step by step, which part of BitZ or BEEP
each step uses.

#pagebreak(weak: true)
= What Hinoki proves <sec-relation>

== Notation
We count from zero, as the code does: $[k] := {0, ..., k - 1}$. (BitZ and BEEP count from one.)
Besides $bb(F)_p$ we use two fields:
- the _small field_ $#Fq2 := bb(F)_q [u] slash (u^2 - 2)$, where $q := 2^64 - 59$ is prime;
- the _binary field_ $#Fb := bb(F)_2 [X] slash (X^128 + X^7 + X^2 + X + 1)$, which BitZ calls
  $bb(F)_(2^nu)$ with $nu = 128$. The element $g := X$ generates the group $#Fb^*$, which has order
  $2^128 - 1$.
For a vector of bits $vb(b)$, we write $pi_p (vb(b))$, $pi_q (vb(b))$ and $pi_2 (vb(b))$ for the
same vector seen in $bb(F)_p$, $bb(F)_q$ and $bb(F)_2$. We drop these maps when the field is
clear. In the other direction, $pi_p^(-1)$ and $pi_q^(-1)$ map an element of $bb(F)_p$ or
$bb(F)_q$ to its representative in $[0, p)$ or $[0, q)$.

For points $vb(r), vb(i)$ with $m$ coordinates, $eq(vb(r), vb(i)) := product_(t in [m]) (r_t i_t + (1 - r_t)(1 - i_t))$.
On binary $vb(i)$ it is 1 at $vb(i) = vb(r)$ and 0 at every other point of ${0, 1}^m$. The
multilinear extension of a vector $vb(v)$ of length $2^m$ is
$MLE[vb(v)](vb(r)) := sum_(vb(i) in {0, 1}^m) eq(vb(r), vb(i)) dot v_vb(i)$. We identify an index
$i in [2^m]$ with its $m$ bits. As in BEEP, codewords are plain letters ($f_0$, $f_1$, $g$) and
messages are bold ($vb(M)$, $vb(g)$). @fig-notation relates our symbols to those of the two papers
and of the code.

#figure(
  kind: image,
  {
    set text(size: 9.5pt)
    table(
      columns: (auto, auto, auto, auto, auto),
      align: (left, left, left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Object*], [*This note*], [*BitZ* #c("bitz")], [*BEEP* #c("beep")], [*Code / `piop.md`*],
      table.hline(stroke: 0.5pt),
      [binary field], [$#Fb$, $g = X$], [$bb(F)_(2^nu)$, $nu = 128$, $g$], [$bb(F)$], [`F128`],
      [slot integers / values], [$vb(f) in bb(Z)^S$, #h(0.2em) $pi_p (vb(f))$], [$vb(f)$, $psi(vb(f))$], [—], [slot values],
      [committed bits], [$vb(b) in {0, 1}^N$, $N = 2^n$], [$bits(vb(f))$], [—], [packed witness bits],
      [bit grid], [$ell_1 times ell_2$ matrix], [$ell_1 times ell_2$], [—], [rows $times$ columns],
      [grid cell], [$b_(i, j) := b_(i + ell_1 j)$], [entry $i$ of $bits(vb(f))_(* j)$], [—], [bit $i$ of column $j$],
      [grid column], [$vb(b)_(* j) := (b_(i, j))_(i in [ell_1])$], [$bits(vb(f))_(* j)$], [—], [column $j$],
      [packed words], [$vb(M) = #Pack _nu (pi_2 (vb(b)))$], [$#Pack _nu compose pi_2 (bits(vb(f)))$], [message $vb(f)$], [data words $M$],
      [masked message], [#mask[$tilde(vb(M))$]], [—], [message $vb(f)$], [$tilde(M)$],
      [first codeword], [$f_0 in cal(C)_0^(equiv 16)$], [$f = #Enc _cal(C)(dots.c)$], [$f in cal(C)^(equiv k)$], [first tree, 16 lanes],
      [tensor weights], [$vb(u)^((1)) = vb(delta)_0 + vb(delta)_1 u$; #h(0.2em) $vb(u)^((2))$], [$vb(u)^((1))$, $vb(u)^((2))$], [—], [row, column weights],
      [integer column folds], [$mu_(j, c)$, #h(0.2em) $c in {0, 1}$], [$mu_j$], [—], [row folds],
      [claim after GKR], [$ip(vb(z), pi_2 (vb(b))) = c'$], [$ip(vb(z), pi_2 (bits(vb(f)))) = c$], [—], [—],
      [packed claim], [$ip(vb(v), vb(M)) = t$], [—], [$ip(vb(f), vb(v)) = mu$], [weights $q_i$, target $t$],
      [fold challenge], [$alpha$], [—], [$alpha$], [$x$],
      [DEEP sample, answers], [$z$; #h(0.2em) $vb(b)_1, vb(b)_2 in #Fb^m$], [—], [$z in cal(Z)$; #h(0.2em) $vb(b)_1, vb(b)_2 = phi_z (dots.c)$], [DEEP points, evaluations],
      [folded virtual word], [$g$, message $vb(g)$], [—], [$g$, $vb(g)$], [—],
      [second codeword], [$f_1 in cal(C)_1^(equiv s)$], [—], [$g' in cal(C)'$], [second tree, $s$ lanes],
      [query counts], [$Q_0$, $Q_1$], [—], [$Q$], [query counts],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Notation in this note, in BitZ, in BEEP and in the code. We follow BitZ for the
    bits and the grid and BEEP for the opening. Where a symbol is taken, we follow the code: the
    BEEP target $mu$ is $t$ here, since $mu$ names the column folds.],
) <fig-notation>

== Bits, slots and the witness grid
The witness is a vector of bits $vb(b) in {0, 1}^N$, where $N = 2^n$. A _slot_ $(o, w)$ is a run
of $w$ consecutive bits that starts at bit $o$, with $0 <= w <= 255$ and $0 <= o <= N - w$. It holds
the integer $sum_(k in [w]) 2^k dot b_(o + k)$, which is zero for $w = 0$. Given slots
$(o_s, w_s)_(s in [S])$, we write $vb(f) in bb(Z)^S$ for the integers they hold, so
$f_s = sum_(k in [w_s]) 2^k b_(o_s + k)$. Equations see these values as $pi_p (vb(f)) in bb(F)_p^S$. In BitZ terms,
$vb(f)$ is the witness over $bb(Z)$ and $vb(b)$ is $bits(vb(f))$.

A slot of width $w$ can only hold integers in $[0, 2^w)$. So the width of a slot is a range check,
and it costs nothing (BitZ Remark 2.4, @fig-bits).

#figure(
  placement: top,
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let s = 0.5
    let cell(i, fill, dash: none, body: none) = {
      rect(
        (i * s, 0), (i * s + s, s),
        fill: fill,
        stroke: if dash == none { 0.4pt + luma(90) } else { (paint: luma(90), thickness: 0.4pt, dash: dash) },
      )
      if body != none { content((i * s + s / 2, s / 2), tiny(body)) }
    }
    // Slots of widths 8, 1, 4 and 255, then the bits of the binary circuit.
    for i in range(0, 8) { cell(i, fp-fill) }
    cell(8, fp-fill.darken(10%))
    for i in range(9, 13) { cell(i, fp-fill) }
    for i in (13, 14, 16, 17) { cell(i, fp-fill.lighten(30%)) }
    cell(15, fp-fill.lighten(30%), body: $dots.c$)
    for i in range(18, 28) { cell(i, fb-fill) }
    for (i, t) in ((0, $b_o$), (7, $b_(o + 7)$), (13, $b_(o')$), (17, $b_(o' + 254)$), (10, $b_a$), (23, $b_(a')$)) {
      content((i * s + s / 2, -0.25), tiny(t))
    }
    // The F_p reading: one integer per slot.
    let brace-y = s + 0.06
    cetz.decorations.brace((0, brace-y), (8 * s, brace-y), amplitude: 0.15)
    cetz.decorations.brace((9 * s, brace-y), (13 * s, brace-y), amplitude: 0.15)
    cetz.decorations.brace((13 * s, brace-y), (18 * s, brace-y), amplitude: 0.15)
    content((4 * s, s + 0.5), tiny[$w = 8$])
    content((11 * s, s + 0.5), tiny[$w = 4$])
    content((15.5 * s, s + 0.5), tiny[$w = 255$, full width])
    line((8.5 * s, s + 0.02), (8.5 * s, s + 0.85), stroke: 0.3pt + luma(110))
    content((8.5 * s, s + 1.0), tiny[$w = 1$])
    content((0, s + 1.5), small[*$bb(F)_p$ reading:* #h(0.2em) slot $(o, w)$ gives $pi_p (sum_(k in [w]) 2^k b_(o + k)) in bb(F)_p$, #h(0.2em) a value below $2^w$], anchor: "west")
    // The F_2 reading: single bits.
    content((18 * s, s + 1.0), small[*$bb(F)_2$ reading:* #h(0.2em) single bits $pi_2 (b_i)$], anchor: "west")
    // A bit equality: one bit, two readings.
    bezier((10 * s + s / 2, -0.45), (23 * s + s / 2, -0.45), (17 * s, -2.9), stroke: (paint: luma(60), thickness: 0.6pt, dash: "dashed"))
    content((17 * s, -1.75), tiny[bit equality $b_a = b_(a')$: one bit, two readings], anchor: "north")
  }),
  caption: [One committed bit vector, read two ways. *$bb(F)_p$ reading.* A slot reads only as many
    bits as its value needs, here 8, 1, 4 or the full 255, as an integer that equations see in
    $bb(F)_p$. A slot of width $w$ holds a value below $2^w$, so its width is a range check at no
    cost. *$bb(F)_2$ reading.* The bits of the binary circuit come after the slots, and its gates read
    and write them one by one. A _bit equality_ says that a bit of a slot and a binary bit are the
    same. It glues the two readings, so a hash computed with gates can feed a Pallas equation.],
) <fig-bits>

#figure(
  placement: top,
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let cw = 0.5
    let rows = 8
    let rh = 0.5
    let cols = 10
    let arith = 4
    for j in range(cols) {
      let fill = if j < arith { fp-fill } else { fb-fill }
      rect((j * cw, 0), (j * cw + cw, -rows * rh), fill: fill, stroke: 0.4pt + luma(90))
      for i in range(1, rows) {
        line((j * cw, -i * rh), (j * cw + cw, -i * rh), stroke: 0.2pt + luma(170))
      }
    }
    // Column-major order.
    line((0.3 * cw, -0.15), (0.3 * cw, -rows * rh + 0.15), mark: (end: ">"), stroke: 0.5pt + ink)
    line((0.3 * cw, -rows * rh + 0.15), (1.3 * cw, -0.15), stroke: (paint: ink, thickness: 0.4pt, dash: "dotted"))
    line((1.3 * cw, -0.15), (1.3 * cw, -rows * rh + 0.15), mark: (end: ">"), stroke: 0.5pt + ink)
    // A slot as a run inside an arithmetic column, and one packed word.
    let lead = (paint: luma(60), thickness: 0.5pt, dash: "dotted")
    rect((2 * cw + 0.06, -3 * rh - 0.02), (3 * cw - 0.06, -6 * rh + 0.02), stroke: 0.9pt + luma(60))
    line((2.5 * cw, -6 * rh), (2.5 * cw, -rows * rh - 1.0), stroke: lead)
    content((2.5 * cw, -rows * rh - 1.05), tiny[a slot], anchor: "north")
    rect(((cols - 1) * cw + 0.04, -0.02), (cols * cw - 0.04, -2 * rh + 0.02), stroke: 0.9pt + darkblue)
    line((cols * cw, -rh), (cols * cw + 0.45, -rh), stroke: lead)
    content((cols * cw + 0.5, -rh), tiny[a word $M_i$ (128 bits)], anchor: "west")
    // Shape.
    cetz.decorations.brace((0, 0.08), (arith * cw, 0.08), amplitude: 0.15)
    content((arith * cw / 2, 0.55), tiny[$A$ arithmetic])
    cetz.decorations.brace((arith * cw, 0.08), (cols * cw, 0.08), amplitude: 0.15)
    content(((arith + cols) * cw / 2, 0.55), tiny[binary-only])
    cetz.decorations.brace((-0.1, -rows * rh), (-0.1, 0), amplitude: 0.15)
    content((-0.4, -rows * rh / 2), tiny[$ell_1$ rows \ $= ell_1 slash 128$ words], anchor: "east")
    cetz.decorations.brace((cols * cw, -rows * rh - 0.14), (0, -rows * rh - 0.14), amplitude: 0.15)
    content((cols * cw / 2 + 0.4, -rows * rh - 0.62), tiny[$ell_2$ columns])
    // Bonsai 2x2 numbers.
    let tx = cols * cw + 0.5
    content((tx, -2.0), small[$b_(i, j) := b_(i + ell_1 j)$], anchor: "west")
    content((tx, -2.7), small[Bonsai 2×2 (@tab-keys):], anchor: "west")
    content((tx, -3.2), small[$n, log ell_1, log ell_2 = 23, 16, 7$], anchor: "west")
    content((tx, -3.65), small[$A = 37$ of 128 columns], anchor: "west")
    content((tx, -4.1), small[512 words per column], anchor: "west")
  }),
  caption: [The bit grid. Each cell is one bit, and bits run down the columns, so a packed word of
    128 consecutive bits lies in one column. The arithmetic columns come first, and Step 4 folds
    only those. The bits of the binary circuit fill the columns after them.],
) <fig-grid>

Steps 3 and 4 view $vb(b)$ as a matrix with $ell_1$ rows and $ell_2$ columns, both powers of two,
with $ell_1 ell_2 = N$. The cell in row $i$ and column $j$ is the bit $b_(i, j) := b_(i + ell_1 dot j)$,
so the matrix is filled column by column, and column $j$ is the vector
$vb(b)_(* j) := (b_(i, j))_(i in [ell_1])$ of $ell_1$ consecutive bits (@fig-grid).

The order is a choice, not a requirement of the protocol. The eq weights of Step 4 factor over
any split of the index bits into row bits and column bits, and BitZ fixes only the shape of the
matrix. Filling by rows would work too. The arithmetic part would then take the first rows, and
each fold would sum only those rows. In both layouts the arithmetic part is a prefix of the
packed message. Hinoki fills by columns, as the code does, for the prover's sake. An integer fold
of Step 4 sums down a column, and a column is a run of $ell_1 slash 128$ whole packed words, since
Step 1 packs every 128 consecutive bits into one element of $#Fb$ and $ell_1 >= 128$. So each fold
reads contiguous memory. BitZ stores its matrix by rows, and it has to transpose words to read a
column (BitZ §6.3).

Steps 3 and 4 read only the first $A$ columns, the _arithmetic_ columns, which hold the slots and
their pads. The bits of the binary circuit fill the columns after them, and no slot reads those
columns, so Step 4 does not fold them. For the 2×2 Bonsai payment $A = 37$ of 128 columns
(@tab-keys). The grid plays no part in the Reed–Solomon encoding of Step 7, which cuts the packed message
into 16 lanes by word index modulo 16.

== From a Halo 2 circuit to constraints on slots <sec-compile>
BitZ proves statements about a vector of integers, and the commitment holds a vector of bits. A
Halo 2 circuit, on the other hand, is a table. In this section we start from the table and
rewrite it, one ingredient at a time, as a list of constraints on the slot values. Each
ingredient gives one piece of the Hinoki relation, which @sec-relation-def then states in full.
Preprocessing does this rewriting once per circuit, and the result is one verification key.

Recall that a Halo 2 circuit is a table with four kinds of columns:
+ _fixed_ columns, including the selectors, which are known at preprocessing;
+ _advice_ columns, which the prover fills;
+ _instance_ columns, which hold the public inputs;
+ _lookup tables_, which are fixed lists of tuples.
A _gate_ is a polynomial in the cells of one row and of rows at fixed offsets (rotations) from it.
It must vanish on every row. A _copy constraint_ says that two cells are equal. A _lookup_ says
that a tuple of cells is a row of a table. The small circuit of @fig-example is our running
example.

#figure(
  placement: none,
  kind: image,
  {
    set text(size: 9.5pt)
    let fx = luma(232)
    let cp1 = rgb("#f6d7a7")
    let cp2 = rgb("#d6c8ee")
    let cp3 = rgb("#f2c4c4")
    let lk = rgb("#d8ecd0")
    let cp4 = rgb("#cde7e5")
    let cp5 = rgb("#f7d2e4")
    let hd(body, fill) = table.cell(fill: fill, body)
    let c(body, fill) = table.cell(fill: fill, body)
    let cst = $sans("const")$
    // The Halo 2 table and the lookup table.
    grid(
      columns: (auto, auto),
      column-gutter: 2.4em,
      align: bottom,
      [
        #align(center, small[*Halo 2 table*])
        #table(
          columns: 8,
          align: center,
          inset: (x: 4pt, top: 3.5pt, bottom: 5.5pt),
          stroke: 0.3pt + luma(150),
          [], hd([$q_"mul"$], fx), hd([$q_"add"$], fx), hd(cst, fx), [$a$], [$b$], [$c$], [$sans("PI")$],
          [0], hd([1], fx), hd([0], fx), hd([], fx), [$a_0$], [$b_0$], c([$c_0$], cp1), c([$y_0$], cp2),
          [1], hd([0], fx), hd([1], fx), c([$5$], cp3), c([$a_1$], cp1), c([$b_1$], cp3), [], [],
          [2], hd([1], fx), hd([0], fx), c([$-3$], cp5), c([$a_2$], cp2), c([$b_2$], cp5), c([$c_2$], cp4), [],
          [3], hd([0], fx), hd([0], fx), hd([], fx), [], [$b_3$], c([$c_3$], cp4), [],
        )
      ],
      [
        #align(center, small[*lookup table $cal(T)$*, $t$ rows])
        #table(
          columns: 4,
          align: center,
          inset: (x: 4pt, top: 3.5pt, bottom: 5.5pt),
          stroke: 0.3pt + luma(150),
          [$r$], hd([$cal(T)_(r, 0)$], fx), hd([$cal(T)_(r, 1)$], fx), [$s_r$],
          [0], hd([$cal(T)_(0, 0)$], fx), hd([$cal(T)_(0, 1)$], fx), [0],
          [1], hd([$cal(T)_(1, 0)$], fx), hd([$cal(T)_(1, 1)$], fx), [0],
          c([2], lk), c([$cal(T)_(2, 0)$], lk), c([$cal(T)_(2, 1)$], lk), c([1], lk),
          [$dots.v$], hd([$dots.v$], fx), hd([$dots.v$], fx), [$dots.v$],
        )
      ],
    )
    v(0.3em)
    align(left)[
      #set par(justify: false)
      *Gate:* #h(0.2em) $q_"mul" dot (a dot b - c) + q_"add" dot (a + b - a_omega) = 0$, where $a_omega$ is $a$ on the next row. \
      *Copies:* #h(0.2em) #box(fill: cp1, inset: 1.5pt)[$c_0 = a_1$], #box(fill: cp2, inset: 1.5pt)[$a_2 = y_0$], #box(fill: cp3, inset: 1.5pt)[$b_1 = #cst _1$], #box(fill: cp5, inset: 1.5pt)[$b_2 = #cst _2$], #box(fill: cp4, inset: 1.5pt)[$c_2 = c_3$]. #h(0.6em) \
      *Lookups:* #h(0.2em) $a_2 in {0, ..., 255}$ (a complete range table) on row 2; #h(0.2em) $(b_3, c_3) in cal(T)$ on row 3.
    ]
    v(0.1em)
    // The slot vector: only advice cells that hold a value.
    align(center)[
      #text(size: 12pt, $arrow.b$) #h(0.3em) #small[preprocessing gives the *slot values $vb(f)$*]
      #v(-0.4em)
      #table(
        columns: 11,
        align: center,
        inset: (x: 4.5pt, top: 3.5pt, bottom: 5.5pt),
        stroke: 0.3pt + luma(150),
        table.cell(stroke: none)[#tiny[from]], tiny[$a_0$], tiny[$b_0$], c(tiny[$c_0 = a_1$], cp1), c(tiny[$a_2 = y_0$], cp2), c(tiny[$c_2 = c_3$], cp4), tiny[$b_3$], c(tiny[row 0], lk), c(tiny[row 1], lk), c(tiny[row 2], lk), c(tiny[$dots.c$], lk),
        table.cell(stroke: none)[#tiny[slot]], [$f_0$], [$f_1$], c([$f_2$], cp1), c([$f_3$], cp2), c([$f_4$], cp4), [$f_5$], c([$s_0$], lk), c([$s_1$], lk), c([$s_2$], lk), c([$dots.c$], lk),
        table.cell(stroke: none)[#tiny[width]], tiny[255], tiny[255], tiny[255], tiny[8], tiny[255], tiny[255], tiny[1], tiny[1], tiny[1], tiny[1],
      )
    ]
    align(left)[
      #set par(justify: false, leading: 0.55em)
      #h(1em) $E_0$: #h(0.3em) $f_0 dot f_1 - f_2 = 0$ #h(1em) (row 0, where $q_"mul" = 1$ and $q_"add" = 0$) \
      #h(1em) $E_1$: #h(0.3em) $f_2 + 5 - f_3 = 0$ #h(1em) (row 1, where $q_"add" = 1$ and $b_1 = #cst _1 = 5$) \
      #h(1em) $E_2$: #h(0.3em) $-3 f_3 - f_4 = 0$ #h(1em) (row 2, where $q_"mul" = 1$ and $b_2 = #cst _2 = -3$) \
      #h(1em) $E_3$: #h(0.3em) $f_3 - y_0 = 0$ #h(1em) (instance equation) \
      #h(1em) $E_4$: #h(0.3em) $s_0 + s_1 + dots.c + s_(t - 1) - 1 = 0$ #h(1em) (exactly one row of $cal(T)$ is selected) \
      #h(1em) $E_5, E_6$: #h(0.3em) $sum_r s_r cal(T)_(r, 0) - f_5 = 0$, #h(0.3em) $sum_r s_r cal(T)_(r, 1) - f_4 = 0$ #h(1em) (the selected row is $(b_3, c_3)$) \
      #h(1em) *No equation* for $a_2 in [0, 256)$: the slot width is 8.
    ]
  },
  caption: [A toy circuit (top) and its slots and equations (bottom), with $pi_p$ dropped. Only
    advice cells that hold a value get a slot. The lookup of $(b_3, c_3)$ adds one selector bit per
    row of the table $cal(T)$, here selecting row 2. The copy $c_2 = c_3$ makes $E_2$ and $E_6$ share
    the slot $f_4$.],
) <fig-example>

#para[Advice cells become slots.] Every advice cell becomes a slot $(o_s, w_s)$, and its value
becomes $f_s$. A copy constraint says that two cells hold the same value, so all the cells of a
copy cycle share one slot. Nothing is left to prove: the cells are the same bits. The width
$w_s$ is the tightest range that the compiler can prove for the cell. A cell that a range lookup
restricts to $[0, 2^k)$ gets $k$ bits, a cell with $x (1 - x) = 0$ gets one bit, and any other cell
gets the full width of 255 bits (254 in some keys). So a range check costs no constraint.

#para[Fixed cells and rotations become constants.] The compiler specializes every gate to every
row. On row $r$, a fixed cell is a known number, and a query at rotation $Delta$ reads the cell on
row $r + Delta$. If the selector is zero on that row, the gate is identically zero and gives
nothing. Otherwise it becomes one _equation_: a polynomial over $bb(F)_p$ in the slot values
$pi_p (vb(f))$, with known coefficients. The fixed columns and the rotations are gone. In
@fig-example, the gate on row 0, where $q_"mul" = 1$ and $q_"add" = 0$, becomes $f_0 dot f_1 - f_2 = 0$.
On row 2 the same gate multiplies $a_2$ by the fixed cell $sans("const")_2 = -3$, so it becomes the
linear equation $-3 f_3 - f_4 = 0$.

#para[Instance cells become public cells.] The instance cells change from one proof to the next, so
they cannot be constants of the verification key. They form the public vector $vb(y) in bb(F)_p^I$, where $I$ is
the number of instance cells, in column order. Only the instance cells are public in this sense:
the fixed cells belong to the circuit, and the verification key holds them. A public cell that the circuit
reads gets a slot $s$ of its own and an _instance equation_ $pi_p (f_s) - y_i = 0$, one equation per
public cell, even when one row reads several. In @fig-example, the copy $a_2 = y_0$ gives
$E_3: f_3 - y_0 = 0$. A gate that reads a public cell reads its slot instead. So the public vector
enters only the instance equations, and only through their constant terms. We write this constant
as $c_j (vb(y))$, a function of the whole public vector: here $c_3 (vb(y)) = -y_0$. In every other
equation $c_j$ is a constant from the fixed cells.

#para[Public cells have bounds to save bits.] The verification key also declares, for each public cell, which
values it may take: any element of $bb(F)_p$, an unsigned integer of at most $k$ bits, or a signed
integer of $k$ bits. The verifier checks these bounds on $vb(y)$ itself, before it reads the proof.
Without a bound, the slot of a public cell needs all 255 bits, since it must be able to hold any
field element. With an unsigned bound of $k$ bits, preprocessing gives the slot $k$ bits, and a
public cell with bound zero becomes the constant 0. So the bounds save witness bits; they add no
constraint that the circuit did not have. We write $cal(Y) subset.eq bb(F)_p^I$ for the set of
public vectors that meet all the bounds.

#para[Lookups become selector slots.] A lookup into a complete range table becomes a slot width, as
above. Any other lookup says that a tuple of cells is a row of a table $cal(T)$ with $t$ rows. It
becomes $t$ one-bit _selector_ slots $s_0, ..., s_(t - 1)$, one per row of $cal(T)$, and a few
equations. Since each $s_r$ is one bit, the equation $sum_r s_r - 1 = 0$ makes exactly one of them
equal to 1; the prover sets $s_r = 1$ for the row that matches. For each column $k$ of the tuple,
the equation $sum_r s_r cal(T)_(r, k) - "input"_k = 0$ then says that the input equals the selected
row. @rem-sinsemilla does better for indexed lookups.

#para[One shape for every equation.] The last paragraphs produced equations of several kinds:
gates, instance equations and lookup equations. To prove them all with one sumcheck, we want one
shape that covers them. Each equation in the toy circuit splits into a constant, a part of degree
one and a product:
#unnumbered[$
  underbrace(underbrace(c_j (vb(y)), "constant") + underbrace(ip(vb(a)_j, pi_p (vb(f))), "degree one"), "affine part") + underbrace(sum_(psi in T_j) product_(i in [d]) psi_i (pi_p (vb(f))), "sum of products") = 0 quad "in" bb(F)_p .
$]
Here $vb(a)_j in bb(F)_p^S$ holds one weight per slot, and $T_j$ lists the products of equation $j$.
Each product is a tuple $psi = (psi_1, ..., psi_d)$ of _affine forms_ on $bb(F)_p^S$, that is, maps
$psi_i (vb(x)) = ip(vb(alpha)_i, vb(x)) + beta_i$ into $bb(F)_p$. @fig-shape writes out every
equation of the toy circuit in this shape. The split resembles that of R1CS, whose constraint
$ip(vb(A)_j, vb(z)) dot ip(vb(B)_j, vb(z)) - ip(vb(C)_j, vb(z)) = 0$ is an affine part plus one
product of two linear forms. Here an equation may have a sum of any number of products, each with
any number of factors, as in CCS #c("stw23"), which generalizes R1CS and Plonkish circuits in the
same way. Unlike CCS, every equation has its own list of products, so the equations need not share
one shape. Three things stand out.

#figure(
  kind: image,
  {
    set text(size: 9.5pt)
    let z = text(fill: luma(170))[$dot$]
    let lk = rgb("#d8ecd0")
    let pr = luma(245)
    let g(body) = table.cell(fill: lk, body)
    let q(body) = table.cell(fill: pr, body)
    table(
      columns: 13,
      align: center + horizon,
      inset: (x: 3.5pt, top: 3pt, bottom: 5pt),
      stroke: none,
      table.hline(stroke: 0.6pt),
      [], [$c_j (vb(y))$], [$f_0$], [$f_1$], [$f_2$], [$f_3$], [$f_4$], [$f_5$], g[$s_0$], g[$s_1$], g[$s_2$], g[$dots.c$], [*products*],
      table.hline(stroke: 0.4pt),
      [$E_0$], [$0$], z, z, [$-1$], z, z, z, g(z), g(z), g(z), g[], [$(psi_1, psi_2)$],
      q[#tiny[$vb(alpha)_1$]], q[], q[$1$], q(z), q(z), q(z), q(z), q(z), q(z), q(z), q(z), q[], q[#tiny[$psi_1 (vb(x)) = x_0$]],
      q[#tiny[$vb(alpha)_2$]], q[], q(z), q[$1$], q(z), q(z), q(z), q(z), q(z), q(z), q(z), q[], q[#tiny[$psi_2 (vb(x)) = x_1$]],
      [$E_1$], [$5$], z, z, [$1$], [$-1$], z, z, g(z), g(z), g(z), g[], [—],
      [$E_2$], [$0$], z, z, z, [$-3$], [$-1$], z, g(z), g(z), g(z), g[], [—],
      [$E_3$], [$-y_0$], z, z, z, [$1$], z, z, g(z), g(z), g(z), g[], [—],
      [$E_4$], [$-1$], z, z, z, z, z, z, g[$1$], g[$1$], g[$1$], g[$dots.c$], [—],
      [$E_5$], [$0$], z, z, z, z, z, [$-1$], g[$cal(T)_(0, 0)$], g[$cal(T)_(1, 0)$], g[$cal(T)_(2, 0)$], g[$dots.c$], [—],
      [$E_6$], [$0$], z, z, z, z, [$-1$], z, g[$cal(T)_(0, 1)$], g[$cal(T)_(1, 1)$], g[$cal(T)_(2, 1)$], g[$dots.c$], [—],
      table.hline(stroke: 0.6pt),
    )
  },
  caption: [The equations of @fig-example in one shape. Row $E_j$ lists the constant $c_j (vb(y))$ and
    the weight vector $vb(a)_j$, one entry per slot; a dot is a zero. The gray rows give the weights
    $vb(alpha)_1, vb(alpha)_2$ of the two factors of the product in $E_0$. The selector slots, in green,
    belong to no row of the Halo 2 table, and $E_4$ to $E_6$ read all of them.],
) <fig-shape>

_The weights range over the whole slot vector._ A Halo 2 gate reads cells at fixed offsets from one
row, so it needs only a few local variables. After unrolling, nothing is local any more. A copy
cycle merges cells of different rows into one slot, and the selector slots of a lookup belong to no
row of the table. Look at $E_5$: its weight vector $vb(a)_5$ has $-1$ on the slot of $b_3$ and the
table entry $cal(T)_(r, 0)$ on each selector slot $s_r$. And $E_6$ puts $-1$ on $f_4$, the slot that
$c_2$ on row 2 and $c_3$ on row 3 share. So $vb(a)_j$ is a vector over all $S$ slots, with few
nonzero entries.

_An equation is a sum of products, and a product is a list of affine factors._ In the toy circuit
only $E_0$ has a product, $f_0 dot f_1$, with the two factors $psi_1 (vb(x)) = x_0$ and
$psi_2 (vb(x)) = x_1$. The circuits that Hinoki proves have larger ones. The elliptic-curve gadgets of Orchard, which the
Ironwood JoinSplit circuit uses for its commitments and scalar multiplications, add two points $P$ and $Q$ into $R = P + Q$ with
the _incomplete addition_ gate. Its first constraint is
#unnumbered[$
  q_"inc" dot ((x_r + x_q + x_p) dot (x_p - x_q)^2 - (y_p - y_q)^2) = 0,
$]
where $(x_p, y_p)$ and $(x_q, y_q)$ are on the current row and $(x_r, y_r)$ on the next
(`halo2_gadgets/src/ecc/chip/add_incomplete.rs`). On a row where $q_"inc" = 1$, write
$x_p, y_p, x_q, y_q, x_r$ also for the slots of these cells. The gate gives one equation with two
products and no affine part:
#align(center, {
  set text(size: 10pt)
  let z = text(fill: luma(170))[$dot$]
  let p1 = rgb("#fbe9d0")
  let p2 = rgb("#e4ddf3")
  let r1(body) = table.cell(fill: p1, body)
  let r2(body) = table.cell(fill: p2, body)
  table(
    columns: 8,
    align: (left + horizon, left + horizon) + (center + horizon,) * 6,
    inset: (x: 5pt, top: 3pt, bottom: 5pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    [], [], [$x_p$], [$y_p$], [$x_q$], [$y_q$], [$x_r$], [constant],
    table.hline(stroke: 0.4pt),
    r1[$psi^((1))$], r1[$psi^((1))_1 = x_r + x_q + x_p$], r1[$1$], r1(z), r1[$1$], r1(z), r1[$1$], r1(z),
    r1[], r1[$psi^((1))_2 = x_p - x_q$], r1[$1$], r1(z), r1[$-1$], r1(z), r1(z), r1(z),
    r1[], r1[$psi^((1))_3 = x_p - x_q$], r1[$1$], r1(z), r1[$-1$], r1(z), r1(z), r1(z),
    r2[$psi^((2))$], r2[$psi^((2))_1 = -y_p + y_q$], r2(z), r2[$-1$], r2(z), r2[$1$], r2(z), r2(z),
    r2[], r2[$psi^((2))_2 = y_p - y_q$], r2(z), r2[$1$], r2(z), r2[$-1$], r2(z), r2(z),
    [$vb(a)_j$], [affine part], z, z, z, z, z, [$c_j = 0$],
    table.hline(stroke: 0.6pt),
  )
})
So $T_j = {psi^((1)), psi^((2))}$, with three factors in $psi^((1))$ and two in $psi^((2))$. A factor may
repeat, and the minus sign is absorbed into one factor. The outer sum over $T_j$ is needed because
a gate is a sum of terms, and a sum of products is in general not one product of affine forms.
Inside each product, on the other hand, the factors stay as they are: expanded, $psi^((1))$ alone
becomes seven monomials. The outer sum costs the protocol nothing. Step 2 batches all equations
into one sum over all their products, whichever equation each product comes from. Without the
outer sum, every extra product would need a slot of its own and one more equation.

_Every factor is affine._ This is what Step 2 needs. Its sumcheck runs over the products and ends
with one value per factor, a weighted sum of the factor over all products. Since every factor is
affine in $pi_p (vb(f))$, so is this value, and the claim that remains is linear in the slots.
Monomials would also qualify, since a monomial is a product of single slots, but expanding can turn
a product of $d$ sums of $k$ terms into $k^d$ monomials. The factored form keeps the number of
products small. The terms of degree one go into $vb(a)_j$, so every product has at least two
factors.

#para[The binary circuit becomes gates on bits.] Hash functions such as BLAKE2 consist of XORs,
ANDs, rotations and additions on words. These are expensive over $bb(F)_p$ but natural over
$bb(F)_2$, where addition is XOR and multiplication is AND. So the application may add a separate
_binary circuit_. The binary circuit is written separately and numbers its own bits, its inputs and
the result of every gate, from 0. Preprocessing places them in $vb(b)$, in the columns after the
arithmetic columns, so in the relation there is only one bit vector $vb(b)$, and a gate refers to
positions of it. Gate $h$ writes one bit, at position $omega_h$ of $vb(b)$:
#unnumbered[$
  b_(omega_h) = glin_h (vb(b)) + gleft_h (vb(b)) dot gright_h (vb(b)) quad "in" bb(F)_2 .
$]
Here $glin_h$, $gleft_h$ and $gright_h$ are affine forms over $bb(F)_2$, that is, XORs of bits of
$vb(b)$ and possibly the constant 1. So a gate is one AND, $gleft_h dot gright_h$, with XORs around
it: $gleft_h$ and $gright_h$ are the two operands, and $glin_h$ is XORed into the result. XOR costs
nothing: an affine form can XOR any number of bits, so a pure XOR needs no gate and no bit of its
own. One AND per gate is enough to build any Boolean circuit.

For example, take the addition of two words $x$ and $y$, bit by bit with a carry $c_i$. The sum bit
$z_i = x_i + y_i + c_i$ is affine, so it needs no gate. The next carry is the majority of $x_i$, $y_i$
and $c_i$, which over $bb(F)_2$ is
#unnumbered[$
  c_(i + 1) = c_i + (x_i + c_i) dot (y_i + c_i), quad "so" quad glin = c_i, quad gleft = x_i + c_i, quad gright = y_i + c_i,
$]
one gate per bit, whose output $b_(omega_h) = c_(i + 1)$ is a committed bit.

#para[Bindings glue the two circuits.] The binary circuit has no public inputs of its own. It meets
the rest of the statement only through _bindings_: a binding says that a run of $w$ of its bits, read
as an integer, equals an advice cell. The Halo 2 circuit declares which advice columns a binary
circuit must bind, and the binary circuit names each cell by its column and row. Preprocessing
follows the copies of that cell to its slot, gives the slot width $w$, and turns the binding into
$w$ _bit equalities_
$b_a = b_(a')$, one per bit, between a bit of the cell's slot and the matching binary bit. A binding to
a constant becomes bit equalities with the constant bits 0 or 1. Through a cell, the binary circuit
can also reach a public cell. The value is then stored twice, once in the slot and once in the
binary bits, but the binary columns skip the folds of Step 4. A 255-bit binding must encode an
integer below $p$; @sec-instantiation covers this check and word additions.

Nothing of the column structure survives (@fig-compile). There is no permutation argument, no committed fixed
column and no univariate polynomial. The price is that Hinoki is not _holographic_. Preprocessing
does not commit to the relation: the verification key holds the whole relation, and the verifier
reads it to compute the weights of the claims. So verification takes time linear in the size of
the circuit (@sec-measurements). A succinct verifier would need a commitment to the relation and
an argument that opens it, as SPARK does for Spartan. The implementation also inlines eligible
private advice by default (@rem-inline).

#remark[Inlining private advice, #pr(998), #pr(1038)][Preprocessing may remove a private advice
  cell by substituting its definition into every equation that uses it. A private advice cell
  defined as a homogeneous linear combination of other cells is replaced by that combination. With
  #pr(998), a full-width private cell that appears exactly once in a defining equation with a
  nonzero constant coefficient is solved for and substituted, provided every rewritten gate stays
  within degree six and 64 expanded terms and the cell is used by at most 20 gates. Public inputs,
  width-restricted cells, lookup inputs and cells bound to binary wires stay. The prover
  reconstructs the removed values in reverse order. Since #pr(1038), inlining is the default, and the
  key switch keys opt out for hardware wallet compatibility. Fewer slots means fewer witness bits,
  at the price of products of higher degree in Step 2. In @fig-example, inlining could remove
  $f_2$, which $E_0$ defines as $f_0 dot f_1$, and turn $E_1$ into $f_0 dot f_1 + 5 - f_3 = 0$. The
  basic protocol keeps one slot per advice cell, so an intermediate value always has a slot,
  as in Halo 2.] <rem-inline>

#remark[Split selection for indexed lookups][For indexed Sinsemilla lookups the compiler splits
  the ten index bits into groups of three, three and four. Both coordinates share a selection
  table and the subset products for each group. The products of the bits of every subset of a
  group are one-bit slots, built with product equations: at most $8 + 8 + 16$ per query,
  counting the index bits themselves and the empty product, in place of 1,024 one-hot selectors. The indicator of an index is a linear form in the subset products of each
  group, so each output coordinate is a cubic expression in these slots with public coefficients,
  and Step 2 handles it as a cubic group over the selection table.] <rem-sinsemilla>

#figure(
  kind: image,
  {
    set text(size: 10pt)
    table(
      columns: (auto, 1fr),
      align: (left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Halo 2 ingredient*], [*What it becomes in #Hin*],
      table.hline(stroke: 0.5pt),
      [fixed columns, selectors], [Constants. Each gate is specialized row by row; the fixed cells become the coefficients of $c_j$, $vb(a)_j$ and $T_j$, and a row whose selector is zero emits nothing.],
      [rotations], [Gone: on row $r$, a query at rotation $Delta$ reads the cell on row $r + Delta$.],
      [advice cells], [Slots $(o_s, w_s)$. The width is the tightest range the compiler can prove for the cell, and full width (254 or 255 bits) otherwise.],
      [copy constraints], [Each copy cycle becomes one wire, i.e. one slot shared by all its cells. A cycle through a fixed cell becomes that constant.],
      [instance cells], [Public cells $vb(y)$, in column order. A public cell that the circuit reads gets a slot $s$ and an instance equation $pi_p (f_s) - y_i = 0$, i.e. $c_j (vb(y)) = -y_i$.],
      [gates], [Equations $c_j (vb(y)) + ip(vb(a)_j, pi_p (vb(f))) + sum_(psi in T_j) product_i psi_i (pi_p (vb(f))) = 0$, with products kept factored.],
      [range checks], [A lookup into a complete table of $2^k$ consecutive values, a gate with the same roots, or $x (1 - x) = 0$ becomes the slot width $k$ or 1. No equation.],
      [4-bit XOR table], [Bit equations: $a_i + b_i - c_i - 2 a_i b_i = 0$ for each of the four bits $i$ of the inputs $a$, $b$ and output $c$, plus one equation tying the fourth column to the high bit of $c$.],
      [other lookups], [For each lookup into a table $cal(T)$ of $t$ rows: $t$ selector slots $s_r$ of width 1 with $sum_r s_r = 1$, and for each column $k$ of the tuple $sum_r s_r cal(T)_(r, k) = "input"_k$.],
      [indexed lookups (Sinsemilla)], [As other lookups, into the table of 1,024 points. @rem-sinsemilla replaces the 1,024 selector slots by subset products of the index bits.],
      [private advice], [Each cell keeps its slot. @rem-inline substitutes eligible private cells by their definitions.],
      [binary circuit], [Gates $b_(omega_h) = glin_h + gleft_h dot gright_h$ on bits of $vb(b)$ in the binary columns. A binding to a cell or a constant becomes one bit equality per bit. A 255-bit binding must encode an integer below $p$.],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [How preprocessing translates a Halo 2 circuit. The verification key also fixes the column lengths
    and the bounds of the public cells.],
) <fig-compile>

#pagebreak(weak: true)
== The relation <sec-relation-def>
We can now collect the pieces. In the definition, a short note in brackets after each object says
which part of the Halo 2 circuit it comes from.

#definition[2.1][The Hinoki relation][
  Let $n, S, I, J, G$ be non-negative integers and let $N := 2^n$. Let $(o_s, w_s)_(s in [S])$ be
  slots of $vb(b)$ _(one per advice cell or copy cycle; the width is a free range check)_, and
  let $cal(Y) subset.eq bb(F)_p^I$ be the set of allowed public vectors _(the instance cells, with
  their declared bounds)_. For each $j in [J]$, let
  - $c_j: bb(F)_p^I -> bb(F)_p$ be affine _(the fixed cells of the specialized gate, and $-y_i$
    for an instance equation)_;
  - $vb(a)_j in bb(F)_p^S$ _(the terms of degree one)_;
  - $T_j$ be a list of tuples $psi = (psi_1, ..., psi_d)$, $d >= 2$, of affine forms on
    $bb(F)_p^S$ _(the products of the gate, kept factored; for example $psi = (f_0, f_1)$ for
    $f_0 dot f_1$)_.
  For each $h in [G]$, let $omega_h in [N]$ _(the bit that gate $h$ writes)_ and let
  $glin_h, gleft_h, gright_h$ be affine forms on $bb(F)_2^N$ _(one AND of the binary circuit, with
  XORs at its inputs and output)_. Let $E$ be a set of pairs $(a, a')$ of bit positions, where $a'$
  may also be $bot$ or $top$, with $b_bot := 0$ and $b_top := 1$ _(a bit of a slot bound to a binary
  bit, or a binary bit bound to a constant)_. The _Hinoki relation_ is
  #unnumbered[$
    #Hin := lr(
      { mat(delim: "(", bb(x) = vb(y) in cal(Y), ; bb(w) = vb(b) in {0, 1}^N)
        mid(|)
        mat(
          delim: #none, align: #left,
          c_j (vb(y)) + ip(vb(a)_j, pi_p (vb(f))) + sum_(psi in T_j) product_i psi_i (pi_p (vb(f))) = 0 #h(0.3em) "in" bb(F)_p, j in [J] ;
          b_(omega_h) = glin_h (vb(b)) + gleft_h (vb(b)) dot gright_h (vb(b)) #h(0.3em) "in" bb(F)_2, h in [G] ;
          b_a = b_(a'), (a, a') in E ;
        ) },
    ) ,
  $]
  where $vb(f) in bb(Z)^S$ holds the integers in the slots, $f_s = sum_(k in [w_s]) 2^k b_(o_s + k)$.
  We call the three types of constraints _algebraic equations_, _binary gates_ and _bit equalities_.
]

#v(0.3em)
#para[Reading the definition.] The statement is the public vector $vb(y)$, and the witness is the
bit vector $vb(b)$. The three kinds of constraints read $vb(b)$ in the two ways of @fig-bits.
- An _algebraic equation_ reads $vb(b)$ through the slot values $pi_p (vb(f))$, and $vb(y)$ only through its
  constant $c_j (vb(y))$. Its products stay factored, which matters in Step 2: the sumcheck there
  ends with one value per factor, and each factor is affine in $pi_p (vb(f))$.
- A _binary gate_ reads single bits $pi_2 (vb(b))$. In the basic protocol the prover commits to every
  bit that a gate reads or writes. @rem-temporary lets gates use products that are never committed.
- A _bit equality_ makes one bit appear in both readings, so a hash computed by gates can feed an
  algebraic equation.
The verifier checks $vb(y) in cal(Y)$ directly; the proof covers the three kinds of constraints.
In the terms of BitZ, #Hin is the "fully hybrid" relation of BitZ Section 2.4.1, with equations
over $bb(F)_p$ instead of over $bb(Z)$.

#pagebreak(weak: true)
= The protocol <sec-protocol>
Hinoki is a non-interactive protocol for #Hin. It is the Fiat–Shamir transform of an interactive
protocol, with domain-separated BLAKE2s-256 transcripts. We describe the interactive protocol in
seven steps (@fig-mapping). This section gives the steps without masks, and @sec-masking adds the
masks.

This section describes the basic protocol. The implementation makes a few changes, each described
in a Remark next to the step it changes (@fig-variants). Each change is small: it alters a
parameter, a layout or a check, and it keeps the chain of claims of @fig-roadmap. The keys of
Sections #ref(<sec-instantiation>, supplement: none) and
#ref(<sec-measurements>, supplement: none) use all of them except @rem-budget. So their numbers, for example the
query counts and the number of final words sent, are those of the changed protocol. The timings and
proof sizes of @sec-measurements predate @rem-fixed and @rem-check: those proofs carry the 32-byte
seed, and their prover ran no public check.

#figure(
  placement: bottom,
  kind: image,
  {
    set text(size: 10pt)
    table(
      columns: (auto, 1fr, auto, auto),
      align: (left, left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Remark*], [*Change to the basic protocol*], [*Pull requests*], [*Deployed keys using it*],
      table.hline(stroke: 0.5pt),
      [@rem-inline], [inline private advice at preprocessing], [#pr(998), #pr(1038)], [all but the key switch keys],
      [@rem-sinsemilla], [subset products in place of one-hot selectors for indexed lookups], [—], [keys with Sinsemilla],
      [@rem-temporary], [gate operands built from uncommitted products], [#pr(988)], [Bonsai payments],
      [@rem-budget], [one joint query budget for both BEEP levels], [#pr(1171), #pr(1238)], [none: studied only],
      [@rem-fold], [second fold of 16 in place of 8], [#pr(1148)], [payments, key switch validity],
      [@rem-sacrifice], [one sacrifice for a batch of Pallas products], [—], [keys with four or more products],
      [@rem-suffix], [zero suffix: shorter final message, fewer queries], [#pr(1082), #pr(1382)], [all],
      [@rem-unsalted], [no leaf salts in the first Merkle tree], [#pr(1072)], [all],
      [@rem-pads], [3,072 compact pads in place of 2,048], [#pr(1126)], [all],
      [@rem-fixed], [fixed pad placement in place of a seeded one, and no seed in the proof], [#pr(1431)], [all],
      [@rem-check], [public check of pad coverage before the prover returns a proof], [#pr(1489)], [all],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Variations of the implementation. A dash means that the change came with the
    implementation rather than a later pull request. The hiding and composed soundness arguments
    for several of them are open; issue #link("https://github.com/zakura-core/common/issues/1283")[\#1283]
    tracks them.],
) <fig-variants>

#figure(
  placement: bottom,
  kind: image,
  {
    set text(size: 10pt)
    table(
      columns: (auto, 1fr, 1fr),
      align: (left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Step*], [*BitZ* #c("bitz")], [*BEEP* #c("beep") and others],
      table.hline(stroke: 0.5pt),
      [1], [Step 1 of §2.1: commit to $#Enc _cal(C) compose #Pack _nu compose pi_2 (bits(vb(f)))$], [the oracle $bb(y) = f_0 in cal(C)_0^(equiv 16)$ of Construction 4.5],
      [2], [— (in the BitZ-SNARK, the PIOP on the projected constraints, §5)], [Hinoki's own sumcheck over $bb(F)_p$],
      [3], [replaces the random prime of Step 3 (Remark 2.1, Construction 4.4 Round 1); the bit sumcheck is the bitification of Step 2], [—],
      [4], [Steps 4–5 of §2.1: Round 2 of Construction 4.4, then GKR (Construction 6.2)], [—],
      [5], [the $bb(F)_2$ part of the hybrid relation, §2.4.1], [—],
      [6], [Step 6 of §2.1: ring switch], [trace packing #c("fs26") instead of #c("dp24")],
      [7], [the IOPP $Pi_"iopp"$ of Construction 4.4], [Construction 4.5 twice: 4 folds, code switch, 3 or 4 folds, then the final message in the clear],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Where each step comes from. The binding evaluations of Step 1 behave like the
    out-of-domain sample of BitZ (Construction 4.4, Round 0) and enter the first BEEP batch.],
) <fig-mapping>

== Step 1: Commitment
Step 1 commits to the witness bits, before the verifier sends any challenge (@fig-messages).

*Pack.* As in BitZ, the prover packs every 128 consecutive bits of $vb(b)$ into one element of
$#Fb$, a _word_:
$M_i := sum_(j in [128]) pi_2 (b_(128 i + j)) dot X^j$, that is, $vb(M) = #Pack _nu (pi_2 (vb(b)))$.
The grid has $N = 2^n$ bits, so $vb(M)$ has $N slash 128$ words. They hold the arithmetic columns,
the binary bits, and zeros after the last binary bit. @sec-masking adds pads to $vb(M)$ and commits
to a masked message #mask[$tilde(vb(M))$] in its place; the rest of Step 1 is the same.

*Encode.* The prover cuts $vb(M)$ into 16 interleaved _lanes_: lane $l$ holds the words whose index
is $l$ modulo 16. It encodes each lane with a Reed–Solomon code $cal(C)_0$, by evaluating it on a
binary subspace with an additive FFT. This gives the codeword
$f_0 = #Enc _(cal(C)_0^(equiv 16))(vb(M))$. We draw $f_0$ as a matrix with one row per lane, so one
_column_ of $f_0$ is the 16 lanes at one evaluation point.

*Commit.* Each column gives one Merkle leaf: the hash of the column and a #mask[32-byte salt]. The
prover sends the root $R_0$.

*Bind.* The verifier samples two points $z_1, z_2 in #Fb$. In the non-interactive protocol they
are a hash of $R_0$, the opening parameters and the number of data words, so the prover cannot
pick them. The prover answers with $e_1, e_2 in #Fb$, the evaluations of the encoded message at
$z_1$ and $z_2$. In BEEP terms this is a sample $z = (z_1, z_2)$ of $m = 2$ points, and
$(e_1, e_2) = phi_z (vb(M)) in #Fb^2$ are its answers; we call them the _binding evaluations_.
They fix the message behind the root: BEEP's list decoding may leave several messages close to
the committed codeword, and only one of them is likely to give these answers. Nothing checks
$e_1, e_2$ yet: they are claims about $vb(M)$, and Step 7 proves them together with the claim of
Step 6. All of this happens before the first circuit challenge, and the transcript also binds the
application domain, the relation digest, the row exponent and the public cells (@fig-commit).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let W = 15.6
    let total = 65536
    let sx(words) = words / total * W
    let msg = fp-fill.mix(fb-fill)
    // Layer 1: the message, not to scale.
    let segs = (
      (5.8, fp-fill, tiny[arithmetic columns: slot bits, then zeros], [18,944]),
      (W - 8.2, fb-fill, tiny[binary bits], [41,450]),
      (2.4, white, tiny[zeros], [5,142]),
    )
    let x0 = 0
    for (w, fill, label, n) in segs {
      rect((x0, 0), (x0 + w, 0.5), fill: fill, stroke: 0.4pt + luma(80))
      content((x0 + w / 2, 0.25), label)
      content((x0 + w / 2, -0.2), tiny[#n words])
      x0 += w
    }
    content((-0.1, 0.25), small[$vb(M)$], anchor: "east")
    content((W / 2, 0.8), small[65,536 words of $#Fb$ $= 2^23$ bits of $vb(b)$, packed])
    // Layer 2: lanes and codeword.
    let ly = -1.9
    let lh = 1.2
    line((1.3, -0.45), (1.3, ly + 0.05), mark: (end: ">"), stroke: 0.5pt)
    content((1.4, -0.95), tiny[lane $l$ (one row) = words $i equiv l$ (mod 16)], anchor: "west")
    rect((0, ly), (2.6, ly - lh), fill: msg, stroke: 0.5pt + luma(80))
    for l in range(1, 16) { line((0, ly - l * lh / 16), (2.6, ly - l * lh / 16), stroke: 0.15pt + luma(150)) }
    content((1.3, ly - lh - 0.25), tiny[16 lanes, 4,096 words each])
    line((2.75, ly - lh / 2), (3.6, ly - lh / 2), mark: (end: ">"), stroke: 0.6pt)
    content((3.17, ly - lh / 2 + 0.33), tiny[$#Enc _(cal(C)_0)$])
    content((3.17, ly - lh / 2 - 0.3), tiny[rate 1/64])
    let cx = 3.75
    let cwid = 11.85
    rect((cx, ly), (cx + cwid, ly - lh), fill: fb-fill, stroke: 0.5pt + luma(80))
    rect((cx, ly), (cx + 0.9, ly - lh), fill: msg, stroke: none)
    content((cx + 0.45, ly - lh - 0.25), tiny[message])
    for l in range(1, 16) { line((cx, ly - l * lh / 16), (cx + cwid, ly - l * lh / 16), stroke: 0.15pt + luma(170)) }
    content((cx + cwid, ly + 0.25), tiny[$f_0 in cal(C)_0^(equiv 16)$: 16 lanes, 262,144 words each (row-wise RS encode)], anchor: "east")
    // Layer 3: one leaf per column, and the tree.
    let lx = cx + 7.6
    rect((lx, ly), (lx + 0.12, ly - lh), fill: darkblue.lighten(40%), stroke: 0.6pt + darkblue)
    line((lx + 0.06, ly - lh), (lx + 0.06, ly - lh - 0.6), stroke: 0.5pt + darkblue)
    content((lx - 0.1, ly - lh - 0.28), tiny[leaf = hash of #mask[salt] and one column of 16 words], anchor: "east")
    let ty = ly - lh - 0.6
    line((cx + 4.4, ty), (cx + cwid - 0.4, ty), (lx + 0.06, ty - 0.85), close: true, fill: luma(245), stroke: 0.4pt + luma(110))
    content((lx + 0.06, ty - 0.3), tiny[Merkle tree, BLAKE2s-256])
    line((lx + 0.06, ty - 0.85), (lx + 0.06, ty - 1.25), stroke: 0.5pt + luma(110))
    rect((lx - 0.55, ty - 1.25), (lx + 0.67, ty - 1.7), fill: white, stroke: 0.5pt + luma(80))
    content((lx + 0.06, ty - 1.475), small[root $R_0$])
    // What is published.
    rect((0, ty - 0.05), (7.6, ty - 1.75), fill: white, stroke: 0.5pt + luma(80))
    content((0.15, ty - 0.3), small[*before any circuit challenge:*], anchor: "west")
    content((0.15, ty - 0.7), small[1. prover sends the root $R_0$], anchor: "west")
    content((0.15, ty - 1.05), small[2. verifier samples $z_1, z_2 in #Fb$ (a hash of $R_0$)], anchor: "west")
    content((0.15, ty - 1.4), small[3. prover sends $(e_1, e_2) = phi_((z_1, z_2))(vb(M)) in #Fb^2$], anchor: "west")
  }),
  caption: [Step 1 for the 2×2 Bonsai payment, without masks and not to scale. The arithmetic
    columns are 37 of the 128 grid columns, each $2^16$ bits long. The message is cut into 16 lanes,
    each lane is Reed–Solomon encoded, and a Merkle leaf holds one column of the codeword.
    @sec-masking shows the masked message that the prover commits to in its place.],
) <fig-commit>

#maps-to[*In BitZ and BEEP.* This is the commitment of BitZ, $f = #Enc _cal(C) compose #Pack _nu compose
  pi_2 (bits(vb(f)))$, with $cal(C) = cal(C)_0^(equiv 16)$ an interleaved code as in BEEP. The map
  $phi_z$ is a zero evader in the sense of BEEP Definition 2.2. The binding evaluations tie the
  root to a message before the circuit challenges, as the out-of-domain sample of BitZ
  Construction 4.4 does.]

#figure(
  placement: top,
  kind: image,
  {
    set text(size: 9.5pt)
    let mk(body) = text(fill: maskred, body)
    table(
      columns: (auto, 1fr, 1fr, auto),
      align: (left, left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Step*], [*Prover sends*], [*Verifier samples*], [*Claim after*],
      table.hline(stroke: 0.5pt),
      [1 commit], [root $R_0$; binding evaluations $e_1, e_2$], [binding points $z_1, z_2$], [commitment],
      [2 $bb(F)_p$], [linear part $lambda$; round polynomials; factors $phi_i$; #mk[two operands per product, two sacrifice differences]], [$vb(tau)$; round challenges; projection $theta$; #mk[sacrifice $tau'$]], [@eq-pallas over $bb(F)_p$],
      [3 limbs], [$L_0, ..., L_24$; bit sumcheck rounds (constant and quadratic coefficients)], [$zeta_0, ..., zeta_24$; $vb(r) in #Fq2^n$], [@eq-fp64 over $#Fq2$],
      [4 BitZ], [column folds $mu_(j, c)$; #mk[Pallas bridge quotient], #mk[3 prime and 2 $bb(F)_q$ quotients]#[;] GKR rounds; #mk[two children and two differences per layer]], [#mk[three 64-bit primes]#[;] GKR challenges], [@eq-binary over $#Fb$],
      [5 gates], [rounds per product layer; operands], [$vb(xi)$; challenges; bit-equality weights; $beta$], [@eq-binary over $#Fb$],
      [6 ring switch], [opening sumcheck rounds; $V_0, ..., V_127$; #mk[blinded seed combination $a$]], [$vb(r)'$; $gamma_0, ..., gamma_127$; final scalar], [@eq-packed over $#Fb$],
      [7 BEEP], [per fold: DEEP evaluations, $h$; second root $R_1$ and its binding evaluations; final message; $Q_0$ columns of $f_0$ and $Q_1$ columns of $f_1$, with #mk[salts]#[;] Merkle siblings], [batching weights; DEEP samples $z$; fold challenges $alpha$; query positions], [accept / reject],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Messages of the seven steps. Entries in red exist only in the masked protocol, which
    also replaces every field message $a$ by $a + P$ (@sec-masking). Proof-of-work nonces are
    omitted.],
) <fig-messages>

== Step 2: From the equations to a linear claim over $bb(F)_p$
Step 2 turns the $J$ equations into one linear claim on the slot values $pi_p (vb(f))$. In short: the
verifier batches the equations, and a sumcheck reduces the batch to claims on single factors.
Each factor is affine in $pi_p (vb(f))$, so these claims are linear, and a random combination of them is
one linear claim:
$
  ip(vb(W), pi_p (vb(f))) = c quad "in" bb(F)_p, quad "for some public" vb(W) in bb(F)_p^S "and" c in bb(F)_p.
$ <eq-pallas>

We now give the details. To batch the equations, the verifier samples
$vb(tau) in bb(F)_p^(ceil(log_2 max(1, J)))$ and weights equation $j$ by $eq(vb(tau), j)$. If
some equation fails, the weighted sum is a nonzero multilinear polynomial in $vb(tau)$, so it
vanishes with probability at most $ceil(log_2 J) slash p$.

*Flatten the products.* Write $w_j := eq(vb(tau), j)$ for the weight of equation $j$, and
distribute it over the three parts of the equation:
#unnumbered[$
  sum_j w_j (c_j (vb(y)) + ip(vb(a)_j, pi_p (vb(f))) + sum_(psi in T_j) product_i psi_i (pi_p (vb(f))))
  = sum_j w_j c_j (vb(y)) + ip(vb(a), pi_p (vb(f))) + sum_j sum_(psi in T_j) w_j product_i psi_i (pi_p (vb(f))),
$]
where $vb(a) := sum_j w_j vb(a)_j$. The first sum is public, and the second is one linear form.
The third is a double sum: over the equations, then over the products of each equation. We give
its terms one index $k in [K]$, where $K := sum_j |T_j|$ is the total number of products. Term $k$
is a product $psi^((k))$ with $d_k$ factors that comes from equation $j(k)$. A product that occurs
in two equations gives two terms, one with the weight of each. A weight is a constant, so it can
be multiplied into any one factor. We multiply it into the last one, and write
#unnumbered[$
  F_i (k) := psi_i^((k))(pi_p (vb(f))) "for" i < d_k, quad F_(d_k)(k) := w_(j(k)) dot psi_(d_k)^((k))(pi_p (vb(f))).
$]
Each $F_i (k)$ is still affine in $pi_p (vb(f))$. The prover sends $lambda := ip(vb(a), pi_p (vb(f)))$,
the value of the linear form, and the verifier computes the first sum itself. Moving both to the
right, the batched equation becomes a claim about a sum over $k$ alone:
#unnumbered[$
  underbrace(sum_(k in [K]) product_(i in [d_k]) F_i (k), "sumcheck over" k) = -lambda - sum_j w_j c_j (vb(y)) .
$]
A sumcheck over the binary index $k$ proves this. Its rounds need a table: one row per term $k$,
one column per factor $i$. Terms with different numbers of factors do not fit in one table, so we
number the terms so that products with the same number of factors are adjacent, and each such
run forms its own table, a _group_. The groups share their rounds (@fig-pallas). The sumcheck ends
at a random point $vb(kappa)$, where the prover sends one value per column of each group:
#unnumbered[$
  phi_i = MLE[F_i](vb(kappa)) = sum_k eq(vb(kappa), k) dot F_i (k).
$]
The verifier checks the last round against the products of the $phi_i$.

*Project to one linear claim.* Each $phi_i$ is a value of an affine function of $pi_p (vb(f))$ with
public coefficients. Write factor $i$ of term $k$ as
$F_i (k) = ip(vb(alpha)_i^((k)), pi_p (vb(f))) + beta_i^((k))$, with the weight $w_(j(k))$ already
multiplied in. Then
#unnumbered[$
  phi_i = ip(vb(A)_i, pi_p (vb(f))) + B_i, quad "where" vb(A)_i := sum_k eq(vb(kappa), k) vb(alpha)_i^((k)) "and" B_i := sum_k eq(vb(kappa), k) beta_i^((k))
$]
are public. So the sumcheck leaves $1 + I$ linear claims, where $I$ counts the columns of all
groups: $ip(vb(a), pi_p (vb(f))) = lambda$, and $ip(vb(A)_i, pi_p (vb(f))) = phi_i - B_i$ for each
column $i$. The verifier samples a _projection challenge_ $theta in bb(F)_p$ and adds the claims
with weights $1, theta, theta^2, ...$:
#unnumbered[$
  ip(underbrace(vb(a) + sum_i theta^i vb(A)_i, vb(W)), pi_p (vb(f))) = underbrace(lambda + sum_i theta^i (phi_i - B_i), c) .
$]
This is the single claim @eq-pallas. If one of the $1 + I$ claims is false, the two sides differ
as polynomials in $theta$ of degree at most $I$, so they agree with probability at most $I slash p$.
With the split selection of @rem-sinsemilla, indexed lookups add a cubic group over the
selection table.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let cw = 1.95
    let rh = 0.5
    let wfill = fp-fill.darken(10%)
    let cell(x, y, body, fill) = {
      rect((x, y), (x + cw, y - rh), fill: fill, stroke: 0.3pt + luma(120))
      content((x + cw / 2, y - rh / 2), tiny(body))
    }
    // One group: its rows, its columns, and the values phi.
    let group(x0, d, ks, title, first) = {
      content((x0 + d * cw / 2, 0.75), tiny[*#title*])
      for i in range(d) {
        content((x0 + i * cw + cw / 2, 0.28), tiny(if i == d - 1 { [factor #(i + 1), $times w_(j(k))$] } else { [factor #(i + 1)] }))
      }
      for (r, k) in ks.enumerate() {
        let y = -r * rh
        if k == none {
          for i in range(d) { content((x0 + i * cw + cw / 2, y - rh / 2), tiny[$dots.v$]) }
        } else {
          content((x0 - 0.08, y - rh / 2), tiny[$k = #k$], anchor: "east")
          for i in range(d) {
            cell(x0 + i * cw, y, $F_#(i + 1) (#k)$, if i == d - 1 { wfill } else { fp-fill })
          }
        }
      }
      let yb = -ks.len() * rh - 0.12
      for i in range(d) {
        let x = x0 + i * cw + cw / 2
        line((x, yb), (x, yb - 0.45), mark: (end: ">"), stroke: 0.6pt + ink)
        content((x, yb - 0.7), tiny[$phi_#(first + i)$])
      }
    }
    group(1.6, 2, ($0$, $1$, none, $K_2 - 1$), [group of two factors], 1)
    group(8.0, 3, ($K_2$, $K_2 + 1$, none, $K - 1$), [group of three factors], 3)
    content((7.8, 1.25), small[each row is one term $k$; the darker last factor carries the weight $w_(j(k))$ of its equation])
    // Sumcheck and projection.
    let y0 = -3.6
    content((7.8, y0), small[sumcheck over $k$ (the groups share their rounds), ending at $vb(kappa)$: #h(0.2em) $phi_i = sum_k eq(vb(kappa), k) dot F_i (k) = ip(vb(A)_i, pi_p (vb(f))) + B_i$])
    content((7.8, y0 - 0.6), small[$1 + I$ linear claims: #h(0.3em) $ip(vb(a), pi_p (vb(f))) = lambda$, #h(0.6em) $ip(vb(A)_i, pi_p (vb(f))) = phi_i - B_i$ #h(0.3em) for $i = 1, ..., I$])
    line((7.8, y0 - 0.85), (7.8, y0 - 1.3), mark: (end: ">"), stroke: 0.5pt)
    content((8.0, y0 - 1.07), tiny[projection challenge $theta$: weights $1, theta, theta^2, ...$], anchor: "west")
    content((7.8, y0 - 1.75), claim(fp-fill)[$ip(vb(a) + sum_i theta^i vb(A)_i, pi_p (vb(f))) = lambda + sum_i theta^i (phi_i - B_i)$, #h(0.3em) that is, $ip(vb(W), pi_p (vb(f))) = c$ #h(0.3em) @eq-pallas])
  }),
  caption: [Step 2 after batching. The terms form one table per number of factors, here two
    factors for $k < K_2$ and three for the rest, with $I = 5$ columns in all. The sumcheck
    collapses each column $i$ to one value $phi_i$, still affine in $pi_p (vb(f))$, and the
    projection challenge $theta$ combines these $I$ claims and the claim on $lambda$ into one.],
) <fig-pallas>

== Step 3: From $bb(F)_p$ to $#Fq2$ through limbs
Step 3 moves the claim from $bb(F)_p$ to the small field $#Fq2$. Why is this needed? Step 4 will
compute the claim in the exponent of $g$, whose order is $2^128 - 1$. An integer sum keeps
its value there only if it stays below $2^128 - 1$. A linear claim over $bb(F)_p$ has 255-bit weights, so
its sums are much larger. BitZ solves this problem by lifting the claim to $bb(Z)$ and reducing it
modulo a random small prime (BitZ Remark 2.1). Hinoki uses a fixed prime $q$ instead. To make
this possible, it first splits @eq-pallas into 25 claims on small integers.

*Lift to $bb(Z)$.* Read the weights as integers, $W'_s := pi_p^(-1) (W_s) in [0, p)$. The slot
values are already integers, so @eq-pallas says that the integer $T := sum_s W'_s f_s$ satisfies
$pi_p (T) = c$. But $T$ has about $255 + 255 + log_2 S$ bits, far more than $q$.

*Split into digits.* Write both factors of every term in base $D := 2^20$, with 13 digits each:
$W'_s = sum_i W_(s, i) D^i$ and $f_s = sum_j f_(s, j) D^j$, with $W_(s, i), f_(s, j) in [D]$.
Multiplying out, but without carries,
$
  T = sum_(k in [25]) D^k L_k, quad "where" L_k := sum_(s in [S]) sum_(i + j = k) W_(s, i) dot f_(s, j) quad "in" bb(Z).
$ <eq-limbs>
Each $L_k$ is a sum of products of two 20-bit digits, so it is small: with $m$ slot digits in total,
$L_k <= m (D - 1)^2$. Preprocessing fixes a bound $B = 2^b$ above this, and requires $B < q$
(the keys use $b <= 63$). A slot of width $w_s$ has only $ceil(w_s slash 20)$ nonzero digits,
and only those are read.

*The reduction* (@fig-limbs)*.* The prover sends $L_0, ..., L_24$. The verifier checks
+ $L_k in [0, B)$ for every $k$, and
+ $sum_k D^k L_k = c$ in $bb(F)_p$.
The claim that remains is that each $L_k$ really is the sum @eq-limbs. Both sides of that claim
lie in $[0, q)$: the left side by check 1, the right side because $f_(s, j) in [D]$ is read from
committed bits. Two integers in $[0, q)$ are equal if and only if they are equal modulo $q$. So
the 25 claims
$
  sum_(s in [S]) sum_(i + j = k) pi_q (W_(s, i)) dot pi_q (f_(s, j)) = pi_q (L_k) quad "in" bb(F)_q, quad k in [25],
$
lose nothing, and from now on we work modulo $q$. If the prover lies about some $L_k$, this
claim is false; if it sends the true $L_k$, check 2 holds only if @eq-pallas does.

*From digits to bits.* Each digit is a run of 20 committed bits, $f_(s, j) = sum_(t in [20]) 2^t b_(o_s + 20 j + t)$,
so each of the 25 claims is linear in the bits. Let $vb(b)^A$ agree with $vb(b)$ on the arithmetic
columns and be zero elsewhere, a public linear function of $vb(b)$ that keeps Step 4 to the
arithmetic columns. The verifier samples $zeta_0, ..., zeta_24 in #Fq2$ and batches
the claims into one: $ip(vb(K), pi_q (vb(b)^A)) = sum_k zeta_k dot L_k$ in $#Fq2$. The public
weight of bit $t$ of digit $j$ of slot $s$ collects every claim that the bit enters:
$K = 2^t sum_i zeta_(i + j) W_(s, i)$. The challenges come from the extension $#Fq2$ because
64-bit challenges alone would leave too large a soundness error. A sumcheck on the product of
$MLE[vb(K)]$ and $MLE[pi_q (vb(b)^A)]$, with one round per address bit, ends at a point
$vb(r) in #Fq2^n$. The verifier computes $eta := MLE[vb(K)](vb(r))$ itself and keeps the claim
$
  eta dot MLE[pi_q (vb(b)^A)](vb(r)) = y quad "in" #Fq2 .
$ <eq-fp64>

#figure(
  kind: image,
  {
    set text(size: 9.5pt)
    table(
      columns: (auto, 1fr, auto),
      align: (left, left, left),
      inset: (x: 5pt, top: 4pt, bottom: 6pt),
      table.hline(stroke: 0.8pt),
      [*Prover*], [*Claim*], [*Verifier*],
      table.hline(stroke: 0.5pt),
      [], [$ip(vb(W), pi_p (vb(f))) = c$ in $bb(F)_p$ #h(0.3em) (from Step 2)], [],
      [], [$T := sum_s pi_p^(-1) (W_s) f_s$ in $bb(Z)$, with $pi_p (T) = c$; about 520 bits], [],
      [sends $L_0, ..., L_24$], [$T = sum_k D^k L_k$, each $L_k$ a sum of digit products @eq-limbs], [checks $0 <= L_k < B < q$ and $sum_k D^k L_k = c$ in $bb(F)_p$],
      [], [25 claims modulo $q$, exact because both sides are below $q$], [],
      [sumcheck rounds], [one batched claim on the bits $vb(b)^A$], [samples $zeta_0, ..., zeta_24$, then the sumcheck challenges $vb(r)$],
      [], [$eta dot MLE[pi_q (vb(b)^A)](vb(r)) = y$ in $#Fq2$ #h(0.3em) @eq-fp64], [computes $eta$],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Step 3 as a chain of claims. The digits turn one 520-bit integer into 25 integers below
    $q$, so reducing modulo the fixed prime $q$ loses nothing.],
) <fig-limbs>

#maps-to[*In BitZ.* BitZ reduces a claim over a large ring by lifting it to $bb(Z)$ and projecting to
  one random prime (Remark 2.1, Round 1 of Construction 4.4): the prover sends the integer value,
  the verifier checks it modulo the old modulus, and a random prime shrinks it. The prime must be
  random, because a false integer claim may still hold modulo a prime that the prover knows in
  advance. Hinoki avoids the projection: the digits make every sum smaller than $q$, so the
  reduction modulo the fixed prime $q$ is exact. The sumcheck with $vb(K)$ is the
  bitification of BitZ Step 2, which expresses a linear claim on $vb(f)$ as one on $bits(vb(f))$.]

== Step 4: BitZ
Step 4 is the heart of BitZ. It moves the claim from $#Fq2$ to $#Fb$, the field of the
commitment. The idea is to compute an integer sum in the exponent. For bits $b_i$ and integers
$d_i$,
#unnumbered[$
  g^(sum_i d_i b_i) = product_i g^(d_i b_i) = product_i (1 + (g^(d_i) - 1) dot b_i),
$]
since $g^(d_i b_i)$ is 1 when $b_i = 0$ and $g^(d_i)$ when $b_i = 1$. The right-hand side is a
product of factors, each affine in one bit, and GKR can prove such products over $#Fb$. The
identity determines the sum only if the sum is below the order $2^128 - 1$ of $g$. This is why Step 3 made
all weights small.

*Fold the columns.* View $vb(b)$ as the matrix of @fig-grid, with $ell_1$ rows and $ell_2$
columns, so $ell_1 ell_2 = N$ and $b_(i, j) := b_(i + ell_1 dot j)$. Split the point as
$vb(r) = (vb(r)_1, vb(r)_2) in #Fq2^(log ell_1) times #Fq2^(log ell_2)$. Then
$eq(vb(r), (i, j)) = eq(vb(r)_1, i) dot eq(vb(r)_2, j)$, so the claim @eq-fp64 has the tensor form
of BitZ:
#unnumbered[$
  eta dot ip(vb(u)^((1)) times.o vb(u)^((2)), pi_q (vb(b)^A)) = y quad "in" #Fq2, quad "with" u_i^((1)) = eq(vb(r)_1, i) "and" u_j^((2)) = eq(vb(r)_2, j).
$]

The row weights lie in $#Fq2$, which has two coordinates over $bb(F)_q$. So we split the row
weight vector into two vectors over $bb(F)_q$, one per coordinate:
#unnumbered[$
  vb(u)^((1)) = vb(delta)_0 + vb(delta)_1 dot u, quad vb(delta)_0, vb(delta)_1 in bb(F)_q^(ell_1), quad "with entries" delta_(i, c) "for" c in {0, 1}.
$]
For each arithmetic column $j in [A]$ and each coordinate $c in {0, 1}$, the prover claims the
integer _column fold_
$
  mu_(j, c) = ip(pi_q^(-1) (vb(delta)_c), vb(b)_(* j)) = sum_(i in [ell_1]) pi_q^(-1) (delta_(i, c)) dot b_(i, j) quad "in" bb(Z).
$ <eq-folds>
The verifier checks that $mu_(j, c) in [0, 2^64 ell_1)$ and that
$eta sum_(j in [A]) eq(vb(r)_2, j) dot (mu_(j, 0) + mu_(j, 1) dot u) = y$ in $#Fq2$. If both
checks pass, the claims @eq-folds imply @eq-fp64, so we continue with @eq-folds.

*Move to the exponent.* Both sides of @eq-folds are below $2^64 ell_1 < 2^128 - 1$. Hence, by the
identity above, @eq-folds holds if and only if
$
  g^(mu_(j, c)) = product_(i in [ell_1]) (1 + (g^(pi_q^(-1) (delta_(i, c))) - 1) dot pi_2 (b_(i, j))) quad "in" #Fb .
$ <eq-exponent>
*Prove the products.* The prover and the verifier run the GKR protocol for batched grand
products of #c("bitz") on the claims @eq-exponent. Each factor is an affine function of one bit,
so GKR outputs a claim of the form
$
  ip(vb(z), pi_2 (vb(b))) = c' quad "in" #Fb, quad "for some public" vb(z) in #Fb^N "and" c' in #Fb .
$ <eq-binary>
*Why one claim?* A GKR circuit may have many outputs. Here it has $2A$, the roots
$g^(mu_(j, c))$, and each is a product tree over $ell_1$ leaves (@fig-bitz). The verifier first
combines all outputs into one claim: the multilinear extension of the output layer at a random
point. Then, as in any GKR, one sumcheck per layer turns a claim on one layer at one point into a
claim on the layer below at one new point. After $log ell_1$ layers, one claim on the leaves
remains, at one point, and the verifier never sees a leaf. Why is this claim linear? A leaf is
$1 + (g^(d_i) - 1) b_(i, j)$, with $d_i := pi_q^(-1)(delta_(i, c))$. So the multilinear extension
of the leaves at a point is one plus a linear form in the bits, which is @eq-binary. The weights
$vb(z)$ come from the eq weights of the point and the public values $g^(d_i) - 1$. Every leaf
takes one of only two values, 1 or $g^(d_i)$. BitZ uses this low entropy to make its prover fast.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let W = 1.3
    let gap = 0.2
    let ch = 0.42
    let trees = 4
    let bx(t) = t * (W + gap)
    let layers = ((0, 0.0, 1), (1, -0.95, 2), (2, -1.9, 4))
    let ly = -3.35
    let leaves = 8
    let node(t, n, k, y) = (bx(t) + (k + 0.5) * W / n, y)
    // Internal layers.
    for (e, y, n) in layers {
      for t in range(trees) {
        for k in range(n) {
          let x0 = bx(t) + k * W / n
          rect((x0, y), (x0 + W / n, y - ch), fill: fb-fill, stroke: 0.3pt + luma(120))
        }
      }
    }
    for t in range(trees) {
      for k in range(leaves) {
        let x0 = bx(t) + k * W / leaves
        rect((x0, ly), (x0 + W / leaves, ly - ch), fill: zq-fill, stroke: 0.3pt + luma(120))
      }
    }
    // Parent-child edges.
    for t in range(trees) {
      for (e, y, n) in layers.slice(0, 2) {
        let (_, y2, n2) = layers.at(e + 1)
        for k in range(n) {
          for b in (0, 1) {
            line((node(t, n, k, y - ch).at(0), y - ch), (node(t, n2, 2 * k + b, y2).at(0), y2), stroke: 0.4pt + luma(110))
          }
        }
      }
    }
    for t in range(trees) {
      content((bx(t) + W / 2, (-1.9 - ch + ly) / 2), tiny[$dots.v$])
      content((bx(t) + W / 2, ly - ch - 0.28), tiny[$(#calc.quo(t, 2), #calc.rem(t, 2))$])
    }
    for t in range(trees) {
      content((bx(t) + W / 2, -ch / 2), tiny[$g^(mu_(#calc.quo(t, 2), #calc.rem(t, 2)))$])
    }
    let ex = bx(trees) + 0.15
    for (e, y, n) in layers { content((ex, y - ch / 2), tiny[$dots.c$], anchor: "west") }
    content((ex, ly - ch / 2), tiny[$dots.c$], anchor: "west")
    content((ex, ly - ch - 0.28), tiny[$(A - 1, 1)$], anchor: "west")
    content((0, ly - ch - 0.75), tiny[leaf $i$ of output $(j, c)$: #h(0.2em) $1 + (g^(d_i) - 1) dot b_(i, j)$, #h(0.2em) $d_i := pi_q^(-1)(delta_(i, c))$, #h(0.2em) $i in [ell_1]$], anchor: "west")
    // Layer names.
    content((-0.25, -ch / 2), tiny[outputs], anchor: "east")
    content((-0.25, -0.95 - ch / 2), tiny[layer 1], anchor: "east")
    content((-0.25, -1.9 - ch / 2), tiny[layer 2], anchor: "east")
    content((-0.25, ly - ch / 2), tiny[leaves], anchor: "east")
    content((-0.25, ly - ch - 0.28), tiny[output $(j, c)$], anchor: "east")
    // Claims, one per layer.
    let xr = ex + 1.0
    let claim(y, body) = content((xr, y - ch / 2), box(fill: fb-fill, inset: (x: 5pt, y: 3.5pt), radius: 2pt, tiny(body)), anchor: "west")
    claim(0.0, [one claim: #h(0.2em) $sum_(j, c) eq(vb(s), (j, c)) dot g^(mu_(j, c))$])
    claim(-0.95, [one claim on layer 1])
    claim(-1.9, [one claim on layer 2])
    claim(ly, [one claim: #h(0.2em) $1 + ip(vb(z), pi_2 (vb(b)))$, #h(0.2em) i.e. @eq-binary])
    let ax = xr + 0.35
    line((ax, -ch - 0.06), (ax, -0.95 + 0.06), mark: (end: ">"), stroke: 0.6pt)
    content((ax + 0.2, -0.95 + 0.25), tiny[sumcheck], anchor: "west")
    line((ax, -0.95 - ch - 0.06), (ax, -1.9 + 0.06), mark: (end: ">"), stroke: 0.6pt)
    content((ax + 0.2, -1.9 + 0.25), tiny[sumcheck], anchor: "west")
    line((ax, -1.9 - ch - 0.06), (ax, ly + 0.06), mark: (end: ">"), stroke: (paint: black, thickness: 0.6pt, dash: "dashed"))
    content((ax + 0.2, (-1.9 - ch + ly) / 2), tiny[one sumcheck per layer, $log ell_1$ in all], anchor: "west")
  }),
  caption: [Step 4 as one batched GKR. The circuit has $2A$ outputs $g^(mu_(j, c))$, each a
    product tree over $ell_1$ leaves. The verifier combines the outputs into one claim at a random
    point $vb(s)$. One sumcheck per layer then moves the claim down one layer, to one new point. The
    last claim, on the leaves, is @eq-binary.],
) <fig-bitz>

#maps-to[*In BitZ.* @eq-folds is the batch of low-magnitude integer claims of BitZ Step 4,
  $ip(pi_q^(-1)(vb(u)^((1))), bits(vb(f))_(* j)) = mu_j$, with $ell_1$ rows and
  $ell_2$ columns; their column $bits(vb(f))_(* j)$ is our $vb(b)_(* j)$, so
  @eq-folds is this claim for each coordinate $c$ of $vb(u)^((1))$. Since $#Fq2$ has two coordinates, there are two folds per column. The
  condition $2^64 ell_1 < 2^128 - 1$ is the BitZ requirement $|bb(F)_q| < (|bb(F)_(2^nu)| - 1) slash ell_1$, with
  room for the second coordinate. GKR is Construction 6.2, and @eq-binary is BitZ's claim (22).]

== Step 5: Binary gates and bit equalities
Step 5 proves the binary gates and the bit equalities, and adds them to the claim @eq-binary. A circuit
without binary bits skips this step. Otherwise the verifier batches the gates with weights
$eq(vb(xi), h)$ at a random point $vb(xi)$:
#unnumbered[$
  sum_(h in [G]) eq(vb(xi), h) dot (b_(omega_h) + glin_h (vb(b)) + gleft_h (vb(b)) dot gright_h (vb(b))) = 0 quad "in" #Fb,
$]
Signs do not matter, since the characteristic is 2. A sumcheck reduces the products
$gleft_h (vb(b)) dot gright_h (vb(b))$ to claims on their operands $gleft_h$ and $gright_h$. The operands are
affine in the bits, so the result is a linear claim on the bits.

The verifier then adds a random linear combination of the bit equalities,
$sum_((a, a') in E) w_(a, a') (b_a + b_(a'))$, with a 16-byte weight per bit drawn from a seeded
stream. This gives a claim $ip(vb(z)_"bin", pi_2 (vb(b))) = c_"bin"$. Finally the verifier samples
$beta$ and adds this claim to the GKR claim: $ip(vb(z) + beta vb(z)_"bin", pi_2 (vb(b))) = c' + beta c_"bin"$. This is again
a claim of the form @eq-binary.

#maps-to[*In BitZ.* This is the hybrid relation of BitZ §2.4.1: constraints over $bb(F)_2$ on the
  same committed bits, proved directly over $#Fb$ and merged with the BitZ output into one linear
  claim before the ring switch. The integer claim $ip(vb(u), bits(vb(f))) = mu$ is never touched,
  since XOR is not linear over $bb(F)_q$. The virtual XOR of BitZ §2.4,
  $ip(vb(z), M vb(g)) = ip(M^T vb(z), vb(g))$, is what the substitution of temporary bits in
  @rem-temporary does.]

#remark[Temporary products, #pr(988)][This variation extends Definition 2.1 with _temporary_
  bits $hat(b) = glin + gleft dot gright$ that are never committed. Each is built from committed
  bits and earlier temporary bits, and the gates read the extended vector $hat(vb(b))$ in place of
  $vb(b)$. Without them, every AND result that feeds another gate needs a committed bit. One sumcheck per
  dependency level, starting at the deepest, reduces them to claims on committed bits.
  Substituting a temporary bit into a linear claim moves its weight onto the bits it is made of,
  and each level costs one masked layer and one sacrifice. The 2×2 Bonsai payment uses 3,146,048
  temporary products, which add sumcheck layers without taking up witness bits (@tab-keys). The
  feature is `unstable-temporary-products`; #pr(988) asks for a review against the Lean model,
  the Fiat–Shamir composition and joint zero knowledge with BEEP.] <rem-temporary>

== Step 6: Ring switch
Step 6 changes what the claim is linear in. After Step 5 the claim is linear in the bits. But the
commitment holds packed words, each holding 128 bits, and a proximity test can only check a claim
that is linear in the words, of the form $ip(vb(v), vb(M)) = t$. Reading one bit of a word is
$bb(F)_2$-linear, but it is not $#Fb$-linear. So the claim must be rewritten. Such a rewriting is
called a _ring switch_ #c("dp24"). Hinoki uses the trace-packing variant of #c("fs26").

*Reduce to one point.* A sumcheck on @eq-binary reduces it to a claim at a point,
$eta' dot MLE[pi_2 (vb(b))](vb(r)') = y'$ over $#Fb$, where $eta' = MLE[vb(z)](vb(r)')$. The first
seven coordinates of $vb(r)'$ select a bit within a word, and the others select a word. Write
$e_i$ for the eq weight of word $i$ and $[X^j] M$ for the coefficient of $X^j$ in $M$, that is,
bit $j$ of the word $M$. The claim then reads
$
  sum_i sum_(j in [128]) e_(i, j) dot [X^j] M_i = y' quad "in" #Fb, quad "with public" e_(i, j) := e_i dot eta' dot eq(vb(r)'_(< 7), j).
$ <eq-bits-claim>
The left-hand side reads bits, so it is not linear in the words. Two facts fix this.

*A bit is a trace.* The trace $Tr(x) := x + x^2 + x^4 + dots.c + x^(2^127)$ maps $#Fb$ onto
$bb(F)_2$, and it is $bb(F)_2$-linear but not $#Fb$-linear. It plays the role that the real part
plays for complex numbers: $op("Re")$ is $bb(R)$-linear but not $bb(C)$-linear, and each
coordinate of $z$ is the real part of $z$ times a constant, since $op("Im")(z) = op("Re")(-i z)$. Likewise, there is a
_dual basis_ $d_0, ..., d_127$ with $Tr(X^i d_j) = 1$ if $i = j$ and 0 otherwise, and then
$[X^j] M = Tr(d_j M)$ for every word $M$.

*Split the claim into its 128 bits.* Take the coefficient of $X^k$ on both sides of
@eq-bits-claim, and write $y'_k := [X^k] y'$. Every bit is 0 or 1, so
$[X^k](e dot [X^j] M) = ([X^k] e) dot [X^j] M$. The coefficients $[X^k] e_(i, j)$ lie in $bb(F)_2$,
so they move inside the trace:
$
  y'_k = sum_(i, j) ([X^k] e_(i, j)) dot Tr(d_j M_i) = Tr(V_k), quad "where" quad V_k := sum_i H_(i, k) dot M_i .
$ <eq-trace-split>
So each $V_k$ is a linear combination of the words, with public weights
$H_(i, k) := sum_(j in [128]) ([X^k] e_(i, j)) dot d_j in #Fb$.

*The reduction.* The prover sends $V_0, ..., V_127$. The verifier checks $Tr(V_k) = y'_k$ for each
$k$, which it can do alone. What remains are the 128 claims $V_k = sum_i H_(i, k) M_i$, each linear
in the words. The verifier batches them with random weights $gamma_k$:
$
  ip(vb(v), vb(M)) = t quad "in" #Fb, quad "where" v_i := sum_(k in [128]) gamma_k dot H_(i, k) quad "and" quad t := sum_(k in [128]) gamma_k dot V_k .
$ <eq-packed>
If some $V_k$ is wrong, @eq-packed is false except with probability $2^(-128)$. If every $V_k$ is
right, then by @eq-trace-split the trace checks pass exactly when @eq-bits-claim holds
(@fig-ring).

*Prover cost.* Computing each $V_k$ from scratch takes 128 passes over the words. Since $e_(i, j)$
is $e_i$ times an in-word weight, the prover first adds up, for each $k$, the words $M_i$ whose
weight $e_i$ has coefficient one at $X^k$. These 128 sums, the _tensor slices_, determine every
$V_k$, so one pass over the words suffices. The slices are never sent.

#figure(
  kind: image,
  {
    set text(size: 9.5pt)
    table(
      columns: (auto, 1fr, auto),
      align: (left, left, left),
      inset: (x: 5pt, top: 4pt, bottom: 6pt),
      table.hline(stroke: 0.8pt),
      [*Prover*], [*Claim*], [*Verifier*],
      table.hline(stroke: 0.5pt),
      [], [$ip(vb(z), pi_2 (vb(b))) = c'$ in $#Fb$ #h(0.3em) (from Step 5)], [],
      [sumcheck rounds], [$sum_(i, j) e_(i, j) dot [X^j] M_i = y'$: reads bits, not linear in words #h(0.3em) @eq-bits-claim], [samples $vb(r)'$],
      [], [128 claims over $bb(F)_2$, one per bit: #h(0.2em) $sum_(i, j) ([X^k] e_(i, j)) dot [X^j] M_i = y'_k$], [],
      [], [bits are traces, $[X^j] M = Tr(d_j M)$, so $Tr(V_k) = y'_k$ @eq-trace-split], [],
      [sends $V_0, ..., V_127$], [$V_k = sum_i H_(i, k) M_i$: 128 claims linear in the words], [checks $Tr(V_k) = y'_k$],
      [], [$ip(vb(v), vb(M)) = t$ in $#Fb$ #h(0.3em) @eq-packed], [samples $gamma_0, ..., gamma_127$],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Step 6 as a chain of claims. Each bit of the claim is the trace of a linear
    combination $V_k$ of the words. The verifier checks the 128 traces itself, and the 128
    combinations batch into one inner product with $vb(M)$ for BEEP.],
) <fig-ring>

#maps-to[*In BitZ.* This is Step 6 of BitZ: the claim is linear in the bits but must become linear
  in the packed words before a code-based proximity test can check it. BitZ uses the ring switch of
  #c("dp24")#[;] Hinoki uses the trace-packing reduction of #c("fs26"), whose output is the same kind
  of claim, $ip(vb(v), vb(M)) = t$.]

== Step 7: Opening with BEEP
Step 7 proves the claim @eq-packed, $ip(vb(v), vb(M)) = t$, against the root $R_0$ of Step 1
(@fig-beep).

*Batch with the binding evaluations.* The binding evaluations of Step 1 are also linear claims
on $vb(M)$: $e_i = phi_(z_i)(vb(M)) = ip(vb(p)_i, vb(M))$ for public weights $vb(p)_i$. The
prover sent them in Step 1, but nothing has checked them yet; so far they only fix which message
the root stands for. The verifier samples $gamma_0, gamma_1, gamma_2$ and batches the three claims
into one:
$
  ip(vb(v)^*, vb(M)) = t^*, quad "where" quad vb(v)^* := gamma_0 vb(v) + gamma_1 vb(p)_1 + gamma_2 vb(p)_2 quad "and" quad t^* := gamma_0 t + gamma_1 e_1 + gamma_2 e_2 .
$ <eq-beep-input>
Hinoki then uses BEEP #c("beep") to prove @eq-beep-input.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let msg = fp-fill.mix(fb-fill)
    let qcol = darkblue.lighten(30%)
    let lanes(x0, y0, w, h, fill, n) = {
      rect((x0, y0), (x0 + w, y0 - h), fill: fill, stroke: 0.5pt + luma(80))
      for l in range(1, n) { line((x0, y0 - l * h / n), (x0 + w, y0 - l * h / n), stroke: 0.12pt + luma(150)) }
    }
    let arrow(a, b) = line(a, b, mark: (end: ">"), stroke: 0.6pt)
    // A Merkle tree with 8 leaves; the root sits at the top.
    let tree(x0, ytop, w, h, root) = {
      let leaf(k) = (x0 + (k + 0.5) * w / 8, ytop - h)
      let pos(level, idx) = {
        let span = calc.pow(2, level)
        (x0 + (idx * span + span / 2) * w / 8, ytop - h + level * h / 3)
      }
      for level in range(1, 4) {
        for idx in range(calc.quo(8, calc.pow(2, level))) {
          line(pos(level, idx), pos(level - 1, 2 * idx), stroke: 0.4pt + luma(110))
          line(pos(level, idx), pos(level - 1, 2 * idx + 1), stroke: 0.4pt + luma(110))
        }
      }
      for level in range(4) {
        for idx in range(calc.quo(8, calc.pow(2, level))) {
          circle(pos(level, idx), radius: if level == 3 { 0.13 } else { 0.07 }, fill: if level == 3 { fb-fill.darken(25%) } else { white }, stroke: 0.4pt)
        }
      }
      content((pos(3, 0).at(0) + 0.25, pos(3, 0).at(1)), small[root #root], anchor: "west")
    }
    let H = 1.6
    let xm = 0.0
    let xc = 3.9
    let xt = 11.0
    // Level 0.
    content((-0.25, -H / 2), small[*level 0*], anchor: "east")
    lanes(xm, 0, 2.4, H, msg, 16)
    content((xm + 1.2, 0.3), small[message $vb(M)$])
    content((xm + 1.2, -H - 0.3), small[16 lanes × 4,096])
    arrow((xm + 2.55, -H / 2), (xc - 0.15, -H / 2))
    content(((xm + 2.55 + xc) / 2, -H / 2 + 0.45), small[encode])
    content(((xm + 2.55 + xc) / 2, -H / 2 - 0.4), small[rate $1 slash 64$])
    lanes(xc, 0, 6.4, H, fb-fill, 16)
    for x in (0.8, 2.1, 3.3, 4.6, 5.7) { rect((xc + x, 0), (xc + x + 0.1, -H), fill: qcol, stroke: none) }
    content((xc + 3.2, 0.3), small[codeword $f_0 in cal(C)_0^(equiv 16)$ #h(0.3em) (Step 1)])
    content((xc, -H - 0.3), small[16 lanes × 262,144], anchor: "west")
    tree(xt, 0.1, 2.4, H + 0.2, $R_0$)
    line((xc + 5.75, -H), (xt + 0.15 - 0.16, -1.7), mark: (end: ">"), stroke: (paint: luma(90), thickness: 0.5pt, dash: "dashed"))
    content((xt + 1.45, -H - 0.45), small[tree 1: one leaf per column])
    content((xt + 1.45, -H - 0.85), small[#mask[salted leaves]])
    // Folds 1 to 4.
    let fy = -H - 1.05
    arrow((xm + 1.2, fy), (xm + 1.2, fy - 1.05))
    content((xm + 1.45, fy - 0.3), small[4 folds, 16 lanes → 1. Each fold: DEEP sample $z in #Fb^m$, answers $vb(b)_1, vb(b)_2 in #Fb^m$,], anchor: "west")
    content((xm + 1.45, fy - 0.75), small[sumcheck round polynomial $h$, challenge $alpha$, then one batched claim], anchor: "west")
    let gy = fy - 1.2
    rect((xm, gy), (xm + 2.4, gy - 0.3), fill: msg, stroke: (paint: luma(80), thickness: 0.6pt, dash: "dashed"))
    content((xm + 2.6, gy - 0.15), small[$vb(g) in #Fb^(4,096)$, never committed: #h(0.2em) $g(x)$ is the fold of column $x$ of $f_0$], anchor: "west")
    // Level 1.
    let y1 = gy - 2.05
    content((-0.25, y1 - H / 2), small[*level 1*], anchor: "east")
    arrow((xm + 0.7, gy - 0.35), (xm + 0.7, y1 + 0.05))
    content((xm + 0.95, gy - 0.6), small[code switch: reshape $vb(g)$ into 16 lanes, encode, and send the root $R_1$ and its binding evaluations.], anchor: "west")
    content((xm + 0.95, gy - 1.05), small[The verifier then checks $Q_0$ columns of $f_0$ against $R_0$ and folds each one.], anchor: "west")
    lanes(xm, y1, 1.4, H, msg, 16)
    content((xm + 0.7, y1 - H - 0.3), small[16 × 256])
    arrow((xm + 1.55, y1 - H / 2), (xc - 0.15, y1 - H / 2))
    content(((xm + 1.55 + xc) / 2, y1 - H / 2 + 0.45), small[encode])
    content(((xm + 1.55 + xc) / 2, y1 - H / 2 - 0.4), small[rate $1 slash 256$])
    lanes(xc, y1, 5.0, H, fb-fill, 16)
    for x in (0.7, 1.9, 3.0, 4.2) { rect((xc + x, y1), (xc + x + 0.1, y1 - H), fill: qcol, stroke: none) }
    content((xc + 2.5, y1 + 0.3), small[codeword $f_1 in cal(C)_1^(equiv 16)$])
    content((xc, y1 - H - 0.3), small[16 lanes × 65,536], anchor: "west")
    tree(xt, y1 + 0.1, 2.4, H + 0.2, $R_1$)
    line((xc + 4.25, y1 - H), (xt + 0.15 - 0.16, y1 - 1.7), mark: (end: ">"), stroke: (paint: luma(90), thickness: 0.5pt, dash: "dashed"))
    content((xt + 1.45, y1 - H - 0.45), small[tree 2: one leaf per column])
    content((xt + 1.45, y1 - H - 0.85), small[#mask[salted leaves]])
    // Folds 5 to 8 and the final message.
    let f2 = y1 - H - 1.05
    arrow((xm + 0.7, f2), (xm + 0.7, f2 - 0.8))
    content((xm + 0.95, f2 - 0.4), small[4 more folds, 16 lanes → 1], anchor: "west")
    let y2 = f2 - 0.95
    rect((xm, y2), (xm + 1.4, y2 - 0.3), fill: msg, stroke: 0.5pt + luma(80))
    content((xm + 1.6, y2 - 0.15), small[final message, 256 words, sent in full. The verifier checks the inner product,], anchor: "west")
    content((xm + 1.6, y2 - 0.6), small[then $Q_1$ columns of $f_1$ against $R_1$.], anchor: "west")
  }),
  caption: [Step 7 for the 2×2 Bonsai payment, with the sizes written next to each block. Each
    level folds the message 16-fold. The code switch re-encodes the folded message at the lower
    rate $1 slash 256$, so the codeword shrinks only 4-fold. Each Merkle leaf is one column of 16
    words, and the dark stripes are the $Q_0$ and $Q_1$ queried columns. Signed Recovery uses a second fold of 8, with 3
    folds and 512 final words. The deployed keys query 37 and 28 columns (@tab-keys) and send 254
    final words (@rem-suffix).],
) <fig-beep>

*Fold.* The claim @eq-beep-input is a sum, $t^* = sum_x v^*_x M_x$, and BEEP runs a sumcheck on
it. Each round, a _fold_, pairs the even and the odd lanes and halves both vectors, as in Ligerito
#c("na25"):
+ The verifier sends a DEEP sample $z = (z_1, ..., z_m)$ of $m$ points. The prover answers with
  $vb(b)_1, vb(b)_2 in #Fb^m$, the evaluations of the even and the odd lanes at these points.
  Preprocessing sets $m$ so that the DEEP error of BEEP Theorem 4.6 is small, which takes $m >= 4$.
+ The prover sends the sumcheck round polynomial $h$: the sum over the pairs $(a, b)$ of
  $((1 - X) v^*_a + X v^*_b) dot ((1 - X) M_a + X M_b)$. It has degree 2, and $h(0) + h(1)$ must
  equal the current target, so the prover sends only its constant and quadratic coefficients.
+ The verifier samples a challenge $alpha$. In both the message and the weights, each pair
  $(a, b)$ becomes $(1 - alpha) a + alpha b$. On each of the first four folds the verifier rejects
  $alpha = 0$, which witness masking relies on (@sec-opening-mask).
+ The new target is $h(alpha)$, batched with the DEEP answers interpolated at $alpha$.
After the fold the claim is again an inner product, between the folded weights and the folded
message, each half as long.

*Code switch.* After four folds the 16 lanes have become one. The folded message
$vb(g) in #Fb^(4,096)$ was never committed. The prover commits to it with a second code
$cal(C)_1$, of lower rate, under a root $R_1$, and sends binding evaluations for it. The verifier
then checks $Q_0$ random columns of $f_0$ against $R_0$ and folds the 16 entries of each column
with the four challenges $alpha$. Each result is one entry of the encoding of $vb(g)$, so it is a
linear claim on $vb(g)$, and these claims join the next batch. The queries are what tie the
sumcheck to the committed codeword: a prover that folds a different message fails them.

*End.* After $log_2 s$ more folds, where the second fold factor $s$ is 8 in the basic protocol
(@rem-fold), the message is short, and the prover sends it in full. The verifier now checks the claim directly: it computes the inner
product of the folded weights with the final message and compares it with the last target. This is
where $vb(v)^*$ and $t^*$, and with them the claim @eq-packed, are finally checked. Last, the
verifier checks $Q_1$ columns of $f_1$ against $R_1$: it folds each column and compares the result
with the encoding of the final message at that position.

Both levels sample distinct columns. The query count of each level follows BEEP Theorem 4.6
(@fig-beep-map) for the
full lane length, with agreement $sqrt(rho_i) + 2^(-8)$, where $rho_i$ is the rate of level $i$.
After a $w$-bit proof-of-work nonce, $Q_i$ is the least count that leaves $128 - w$ bits of security, plus one.

#figure(
  kind: image,
  {
    set text(size: 10pt)
    table(
      columns: (auto, 1fr, 1fr),
      align: (left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Hinoki*], [*BEEP* #c("beep")], [*Relation after*],
      table.hline(stroke: 0.5pt),
      [batch @eq-packed with $e_1, e_2$], [input claim $ip(vb(f), vb(v)) = mu$ of $cal(R)_(cal(C)^(equiv k))$], [$cal(R)_(cal(C)_0^(equiv 16))$, oracle $f_0$],
      [one fold], [Construction 4.1: Round 1 DEEP sample $z$, answers $vb(b)_1, vb(b)_2$; Round 2 $h(X)$ and challenge $alpha$; Round 3 batch with $vb(gamma)$], [interleaving halves: $16 -> 8 -> 4 -> 2 -> 1$],
      [four folds], [Step 1 of Construction 4.5 with $log k = 4$], [$cal(R)_(cal(C)_0)$, virtual oracle $g$],
      [second root, binding evaluations, $Q_0$ columns], [Step 2 of Construction 4.5 (code switch): new oracle $g'$, OOD answers $vb(b)'$, queries $f_1, ..., x_Q$, batch], [$cal(R)_(cal(C)_1^(equiv s))$, oracle $f_1$],
      [3 or 4 folds], [Step 1 of Construction 4.5 again, $log k = log s$], [$cal(R)_(cal(C)_1)$],
      [final message, $Q_1$ columns], [in place of a further code switch, the message is sent in the clear and checked at $Q_1$ positions of $f_1$], [—],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [Step 7 as BEEP. The soundness errors of each round are those of BEEP Theorems 4.3 and
    4.6. Hinoki adds the binding evaluations of the first root, an interleaved first fold, distinct
    query positions, the direct check of the final message and proof of work.],
) <fig-beep-map>

#remark[Joint query budget, studied in #pr(1171), #pr(1238), not deployed][The implementation gives
  each BEEP level half of the sampling error budget, and no key departs from this rule. The two
  pull requests study a joint budget instead: keep the second-level count, and take the smallest
  first-level count whose error fits what remains of the modeled budget of both levels. The two
  rules pick the same counts except in a narrow band of data words above each step of the
  first-level count, where the joint budget saves one first-level query, about 600 bytes. At the
  payment sizes of that study, 60,599 and 98,975 data words, both rules give 37 + 28 and 35 + 27
  queries. @tab-keys was measured with 100,352 data words for the 5×5 payment, which lies in such
  a band: the deployed rule gives the 36 + 27 shown there, and a joint budget would give 35 + 27.
  The study, `docs/research/beep-query-budget.md`, keeps the current rule until a composed
  Fiat–Shamir argument covers BEEP's adaptive transcripts and proof of work.] <rem-budget>

#remark[Second fold factor, #pr(1148)][The payment and key switch validity keys fold the second
  BEEP level by $s = 16$ rather than 8. This halves the final message and doubles the width of a
  second-level column. For these keys the final message is the larger share of the proof, so the
  proof shrinks; the Recovery keys keep $s = 8$.] <rem-fold>

#pagebreak(weak: true)
= Masking <sec-masking>
Without masks, the messages of Steps 2 to 7 reveal information about the witness. For example, a
sumcheck round polynomial depends on the witness. This section explains how Hinoki hides these
messages. The idea is the same in every step:
+ In Step 1, the prover commits to random _pads_ together with the witness.
+ Every value that the prover sends is masked by a pad, or is a public function of the
  challenges.
+ A check that the verifier would make on a hidden value becomes a linear claim on the pads.
+ All these claims join the final inner product, which BEEP checks in Step 7.
We draw masked values in #mask[red]. A proof that the whole transcript hides the witness is still
open #c("hinoki").

*Words, pads and masks.* A _word_ is an element of $#Fb$, the unit of the committed message. A
_pad_ is a uniformly random value that the prover commits to in Step 1 and never reveals. To _mask_
a value is to add a pad to it, or to XOR one into it (@sec-masking-integers). A pad is a field
element, a few bits or a whole word, depending on the step that uses it. The pads come in five
families (@fig-mask-table).

*The committed message.* With masks, the prover commits to #mask[$tilde(vb(M))$] in place of
$vb(M)$ (@fig-pads). The prover builds it in four steps:
+ _Arithmetic pads._ Steps 2 to 4 read their pads (the Pallas pads, the pads in $#Fq2$ and the
  integer pads) like witness bits, so these pads go into the bit grid, right after the last binary
  bit. The zero words left at the end of the grid are dropped. The zeros between the slot bits and
  the first binary column stay, because the binary bits must start a new column. The pads need not
  sit in the arithmetic columns: every claim is a weighted sum over $vb(b)$ with public weights,
  and the weights can point anywhere. Only the column folds of Step 4 need whole columns, and
  they do not read the pads. Each pad is read by its own GKR leaves instead, which are affine in
  its bits wherever they lie (@sec-masking-integers), so the claim @eq-binary reaches the pads too.
+ _Binary mask words._ Steps 4 to 6 (GKR, the gate and opening sumchecks, trace packing) use their
  pads as whole words of $#Fb$, so these pads are appended after the grid: 960 words here. The
  first two steps give 61,776 _data words_.
+ _Compact pads._ 3,072 words come first: fresh random pads, and zeros in the pad positions that
  the key does not use. The pads hide what BEEP itself reveals in Step 7 (@sec-opening-mask).
  Putting them first gives each pad the same position in every key, so its lane and its block of
  the final fold do not depend on the length of the data. Data first would also work, with pad
  positions that change from key to key.
+ _Zeros and fillers._ Reed–Solomon encoding needs a power-of-two length, here 65,536 words. In
  the basic layout the data ends at the end of this domain, so 512 zero words remain between the
  pads and the data; @rem-suffix moves them to the end. Witness masking works on whole blocks of
  $16 s = 256$ words, where $s$ is the second fold factor of Step 7 (16 in this key, @rem-fold):
  one block folds into one final-message word. The first data word is not at the start of its block, so the 176 words
  before it are zero data words, the _fillers_. Witness masking covers them like data, so that the
  block's folded words carry pads.
Finally, witness masking adds copies of the compact pads to the data and the fillers
(@sec-opening-mask).

#figure(
  placement: none,
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let W = 15.6
    let x0 = 0
    let segs = (
      (2.0, maskred.lighten(88%), small[#mask[compact] \ #mask[pads]], [3,072]),
      (1.5, white, small[zeros], [512]),
      (1.5, luma(235), small[fillers], [176]),
      (3.2, fp-fill, small[arithmetic \ witness bits], [18,944]),
      (3.2, fb-fill, small[binary \ witness bits], [41,450]),
      (2.0, maskred.lighten(65%), small[#text(fill: maskred.darken(35%))[arithmetic] \ #text(fill: maskred.darken(35%))[pads]], [422]),
      (2.2, maskred.lighten(88%), small[#mask[binary mask]], [960]),
    )
    for (w, fill, lab, n) in segs {
      rect((x0, 0), (x0 + w, 1.0), fill: fill, stroke: 0.4pt + luma(80))
      content((x0 + w / 2, 0.5), align(center, lab))
      if n != none { content((x0 + w / 2, -0.25), small[#n words]) }
      x0 += w
    }
    content((W, -0.7), small[#mask[pads of Steps 2--4: 143 Pallas, 46 in $#Fq2$, 105 integer]], anchor: "east")
    cetz.decorations.brace((W, -1.4), (3.5, -1.4), amplitude: 0.15)
    content((9.55, -1.85), small[masked by copies of the compact pads: the 176 fillers and the 61,776 data words])
    content((W / 2, 1.4), small[committed message $tilde(vb(M))$ of the 2×2 Bonsai payment: 65,536 words of $#Fb$])
  }),
  caption: [The masked message, in the order of the code. The binary witness bits start a new
    grid column after the 37 arithmetic columns, and the pads of Steps 2 to 4 follow the last binary
    bit. The compact pads are 1,280 reserved pads, then groups of 15 homes and one independent pad
    (@sec-opening-mask). All pads are committed in Step 1, and the verifier never sees them in the
    clear.],
) <fig-pads>

#figure(
  placement: none,
  kind: image,
  {
    set text(size: 10pt)
    table(
      columns: (auto, 1fr, 1fr),
      align: (left, left, left),
      inset: (x: 4pt, top: 3pt, bottom: 5pt),
      table.hline(stroke: 0.8pt),
      [*Pads*], [*Hide*], [*How the verifier compensates*],
      table.hline(stroke: 0.5pt),
      [#mask[Pallas pads]], [Step 2: $lambda$, round coefficients, $phi_i$, product operands, triples], [linear checks on the pads; triples checked by sacrifice],
      [#mask[pads in $#Fq2$]], [Step 3: constant and quadratic coefficient of each of the $n = 23$ rounds], [the running claim becomes affine in the pads],
      [#mask[integer pads]], [$tilde(L)_k$ (25), $tilde(mu)_(j, c)$ (74), quotients (6)], [identity @eq-xor: extra GKR leaves on pad bits],
      [#mask[binary mask words]], [GKR rounds, Step 5 and opening sumchecks, trace packing], [mask term $U$, seeds $Y_k$ and blinds $r$, $r^2$ in the final claim],
      [#mask[compact pads]], [codeword columns, binding and DEEP evaluations, final message], [the weight at each home is the sum of the weights of its copies, so the pads cancel],
      table.hline(stroke: 0.8pt),
    )
  },
  caption: [The five families of pads, what each one hides, and how the verifier accounts for
    it.],
) <fig-mask-table>


== Field elements <sec-masking-fields>
In Steps 2 to 6, the prover hides a field value $a$ by sending $a + #mask[$P$]$, where #mask[$P$]
is a pad in the same field. A linear check on $a$ then becomes a linear claim on the pad. For
example, the prover sends a sumcheck round polynomial $s(X)$ as $s(X) + #mask[$P(X)$]$, one
coefficient at a time. The verifier's running claim then becomes an affine expression in the
committed pads:
#unnumbered[$
  "announced" + mask(sum_m c_m P_m), quad "with public" c_m,
$]
which is checked at the very end, as part of the opening.

Products need more care, since the product of two masked values is not a masked product. Hinoki
uses committed multiplication triples #c("beaver") and checks them by sacrifice #c("spdz"). To
multiply two hidden values $phi$ and $phi'$, the prover uses a committed triple
$(#mask[$P_1$], #mask[$P_2$], #mask[$P_3$])$ with $#mask[$P_3$] = #mask[$P_1$] #mask[$P_2$]$. It
sends $X = phi + #mask[$P_1$]$ and $Y = phi' + #mask[$P_2$]$. Then the product is affine in the
pads:
#unnumbered[$
  phi dot phi' = X Y - Y mask(P_1) - X mask(P_2) + mask(P_3) .
$]
But this is correct only if the triple is correct. To check it, the prover sacrifices a second
triple $(#mask[$P'_1$], #mask[$P'_2$], #mask[$P'_3$])$. After a challenge $tau' != 0$, the prover
sends $D = #mask[$P_1$] - tau' #mask[$P'_1$]$ and $E = #mask[$P_2$] - #mask[$P'_2$]$, and the
verifier adds the linear claim
#unnumbered[$
  D E - mask(P_3) + tau' mask(P'_3) + tau' E mask(P'_1) + D mask(P'_2) = 0, quad "i.e." quad mask(P_1 P_2 - P_3) = tau' (mask(P'_1 P'_2 - P'_3)) .
$]
If one triple is wrong, the two sides differ for all but one value of $tau'$. Each terminal Pallas
product has its own triple and sacrifice. GKR and the binary circuit use one sacrifice per layer.

#remark[Batched sacrifice][With four or more terminal Pallas products, the implementation checks
  the triples together. After the projection challenge, one sumcheck reduces all the triple
  equations $mask(P_3) = mask(P_1) mask(P_2)$ to one, which is checked by a single sacrifice. With
  fewer products it checks each triple separately.] <rem-sacrifice>

== Integers <sec-masking-integers>
The integers $L_k$ of Step 3 and $mu_(j, c)$ of Step 4 cannot be masked by adding a field
element, since the verifier checks their size. Instead the prover sends
$tilde(L)_k := L_k xor #mask[$P_k$]$ and $tilde(mu)_(j, c) := mu_(j, c) xor #mask[$P_(j, c)$]$,
where $xor$ is bitwise XOR with a committed pad of the same width. The verifier checks the widths
of the masked values. How does the verifier recover $mu_(j, c)$ from $tilde(mu)_(j, c)$? Write
#mask[$P_(j, c, i)$] for bit $i$ of the pad, and let $sigma_i := 1$ if bit $i$ of
$tilde(mu)_(j, c)$ is zero and $sigma_i := -1$ otherwise. XOR with a pad bit adds $sigma_i 2^i$
when the pad bit is one, so
$
  mu_(j, c) = tilde(mu)_(j, c) + sum_(i in [64 + log ell_1]) sigma_i dot 2^i dot mask(P_(j, c, i)) quad "in" bb(Z),
$ <eq-xor>
and similarly for $L_k$. The correction is linear in the pad bits, so it fits the exponent trick
of Step 4. In @eq-exponent the left-hand side becomes $g^(tilde(mu)_(j, c))$, and the right-hand
side gets extra factors $1 + (g^(-sigma_i dot 2^i) - 1) dot #mask[$P_(j, c, i)$]$. Each of them is
again an affine function of one committed bit:
#unnumbered[$
  g^(tilde(mu)_(j, c)) = product_(i in [ell_1]) (1 + (g^(d_i) - 1) b_(i, j)) dot mask(product_(i in [64 + log ell_1]) (1 + (g^(-sigma_i 2^i) - 1) P_(j, c, i))) .
$]

Masking the integers creates one more problem. In Steps 3 and 4 the verifier checked the $L_k$
against @eq-pallas modulo $p$ (check 2 of Step 3), and the $mu_(j, c)$ against both coordinates of
@eq-fp64 modulo $q$. The verifier no longer sees $L_k$ or $mu_(j, c)$, so these checks
become congruences on committed bits. A congruence is not an identity over $bb(Z)$, so the exponent
trick does not apply directly. The fix is to send the quotient. In general, let
$sum_k r_k dot beta_k equiv e thin (mod m)$ be a congruence on committed bits $beta_k$, with
public $r_k, e in [0, m - 1]$. The prover sends the quotient $Q$, masked as in @eq-xor, such that
$
  sum_k r_k dot beta_k = e + m dot Q quad "in" bb(Z).
$ <eq-quotient>
For $m = q$ this is a small identity, which GKR checks in the exponent. For $m = p$ the sum is too
large for the exponent. So the prover first sends the masked quotient $Q$ for $m = p$. Only then
does the transcript supply three distinct 64-bit primes, and the prover sends masked quotients for
@eq-quotient reduced modulo each prime. It also sends the quotients for both coordinates modulo
$q$. All six quotients have 24 bits. GKR checks the five small identities next to the column folds
(@fig-bridge). A false identity over $bb(Z)$ has a nonzero residual below $2^279$, so few 64-bit
primes divide it, and three random primes catch it except with small probability. This is the
projection of BitZ Remark 2.1 that Step 3 avoided: the quotient $Q$ fixes the integer, as BitZ's
$mu'$ does, before the random primes are known. Here it costs little, because it applies only to
one short identity on 25 masked integers, not to the whole witness.

#figure(
  {
    set text(size: 9.5pt)
    let ml(body) = text(fill: maskred, body)
    diagram(
      spacing: (5mm, 6mm),
      node-stroke: 0.45pt + luma(120),
      node-inset: 6.5pt,
      node-corner-radius: 2pt,
      edge-stroke: 0.6pt,
      mark-scale: 70%,
      node((0, 0), [$sum_k D^k tilde(L)_k + mask("pad corrections") equiv c thin (mod p)$], name: <cong>, fill: fp-fill),
      node((0, 1), [#ml[masked quotient $Q$], #h(0.2em) 24 bits], name: <q>, fill: maskred.lighten(88%)),
      node((0, 2), [three distinct 64-bit primes $q_1, q_2, q_3$ from the transcript], name: <primes>),
      node((0, 3), [#ml[3 masked quotients] mod $q_1, q_2, q_3$; #h(0.2em) #ml[2 masked quotients] mod $q$ for @eq-fp64], name: <small>, fill: maskred.lighten(88%)),
      node((0, 4), [five bounded integer products, checked by GKR next to the $2A$ column folds], name: <gkr>, fill: fb-fill),
      edge(<cong>, <q>, "-|>", text(size: 8.5pt)[lift to $bb(Z)$: $= e + p Q$], label-side: left),
      edge(<q>, <primes>, "-|>", text(size: 8.5pt)[$Q$ fixed first], label-side: left),
      edge(<primes>, <small>, "-|>"),
      edge(<small>, <gkr>, "-|>", text(size: 8.5pt)[$|"residual"| < 2^90$], label-side: left),
    )
  },
  caption: [The bridge in the masked protocol. Because the verifier sees only $tilde(L)_k$, the
    check $sum_k D^k L_k = c$ of Step 3 becomes a congruence on committed bits. Its quotient is
    fixed before the primes are known, and each prime turns it into a small exact identity in the
    exponent.],
) <fig-bridge>

== The opening <sec-opening-mask>
Steps 6 and 7 also reveal values that depend on the witness: the 128 values $V_k$ of the ring
switch, and the linear functions of the message that BEEP opens. This section hides both.

#para[The ring switch.] Because of the masks of the earlier steps, the claim of Step 6 carries an
extra term #mask[$U$]: the part that comes from the mask words of GKR, the circuit and the
opening sumcheck. Fix an element $d$ of trace one. In place of $V_k$, the prover sends
#unnumbered[$
  V_k + d_k mask(U) + d dot y'_k + mask(Y_k^2 + Y_k)
$]
for a fresh committed seed #mask[$Y_k$]. Each term has a job:
+ $d_k #mask[$U$]$ adds bit $k$ of #mask[$U$] to the trace, since $Tr(d_k x) = [X^k] x$. So the
  check covers the masked claim.
+ $d dot y'_k$ adds the bit $y'_k$ to the trace. So the verifier checks that all 128 traces are
  zero.
+ #mask[$Y_k^2 + Y_k$] has trace zero, since $Tr(Y^2) = Tr(Y)$. So it hides $V_k$ without changing
  its trace.
The seeds must then leave the batched claim. The verifier samples $chi_0, ..., chi_127$ and
batches with weights $chi_k^2$, and the prover sends $a = #mask[$r$] + sum_k chi_k #mask[$Y_k$]$ for
a random blind #mask[$r$]. In characteristic 2, squaring is linear, so
$a^2 = #mask[$r^2$] + sum_k chi_k^2 #mask[$Y_k^2$]$, and the quadratic seed terms become linear in
the committed word #mask[$r^2$]. A fresh challenge combines all checks into @eq-packed, extended to
the seeds and the blinding words #mask[$r$] and #mask[$r^2$].

#para[Witness masking.] BEEP discloses linear functions of the committed message: each queried
column (one value per lane), the binding and DEEP evaluations, and the final message, each of whose
words combines one block of $16 s$ words. A value that depended on data words alone would leak
information about them. Here the fillers and every word after them count as data, including the
pads of Steps 2 to 6: those pads hide earlier messages, so they must not leak either.

_Why a pool of pads?_ The number of disclosed values is small, and it does not grow with the data:
1,806 for the largest deployed key (@rem-pads). So a fixed pool of pads can hide all of them,
provided every data word depends on the pool. The pool is the 3,072 compact pads at the start of
#mask[$tilde(vb(M))$] (@fig-pads). A fresh pad next to every data word would also work, but it
would double the message.

_The fixed placement._ Witness masking adds each pad to a fixed set of data words, chosen by
position alone (@fig-placement). We describe it for $s = 16$, as in the 2×2 Bonsai payment, so a
block has 256 words. A block is 16 _groups_ of 16 consecutive words. A group holds one word of each
of the 16 lanes, at the same position, and the first four folds of Step 7 turn it into one word of
the folded message $vb(g)$. The 3,072 pads fill the first 12 blocks, in three parts:
+ _Reserved pads._ The first 1,280 words are independent pads. They are never copied, so they act
  as plain randomness. The part of the hiding argument that rests on the structure of the code
  needs such pads at the front of the message (issue
  #link("https://github.com/zakura-core/common/issues/1224")[\#1224]).
+ _Homes._ The other 1,792 words form 112 groups. The first 15 words of each group are _homes_:
  each holds a pad that is also added to some data words. A home that the key does not need holds
  zero.
+ _Independent pads._ The last word of each of these 112 groups is an independent pad. Its homes
  repeat pads that occur elsewhere, and this pad keeps the group's folded word covered.
The data words get their pads by position. In the first 76 occupied blocks, each group of 16 words
gets a pad of its own, added to all 16 words. In every later block, the whole block of 256 words
gets one pad. With the zero suffix of @rem-suffix the occupied blocks start right after the pads,
so the groups cover blocks 12 to 87 and the whole blocks start at block 88. The fillers are masked
like data. Counting from zero, the $k$-th copied pad lives in home $k mod 15$ of group
$floor(k slash 15)$ after the reserve. The 2×2 payment uses 1,382 of the 1,680 homes and the 5×5 payment 1,532. The homes
run out at 138,240 data words. A key with $s = 8$ has blocks of 128 words: its pads fill the first
24 blocks, its groups cover blocks 24 to 87, and its homes run out at 157,696 data words.

_The weights._ The pad is added as it is, with no multiplier. Let $S_h$ be the set of data words
that get the pad #mask[$P_h$] that lives at home $h$. Then
#unnumbered[$
  tilde(M)_i = M_i + mask(P_h) "for" i in S_h, quad tilde(M)_h = mask(P_h), quad tilde(v)_i = v_i, quad tilde(v)_h = sum_(i in S_h) v_i ,
$]
and the reserved and independent pads get weight zero. Then
$ip(tilde(vb(v)), tilde(vb(M))) = ip(vb(v), vb(M)) = t$, because each pad appears once at its home
and once in its copies, with the same total weight, and the characteristic is 2. The verifier
computes $tilde(vb(v))$ from $vb(v)$ and the key alone.

_Why every disclosed value carries pads._ Every linear function of #mask[$tilde(vb(M))$] is the same
function of $vb(M)$ plus a combination of pads. The structure puts pads into each kind of disclosed
value:
+ _Lanes of the first level._ Each lane holds one word of every group. So in the first 76 occupied
  blocks every word of a lane carries a different pad, and in a later block the 16 words of a lane
  share the block's pad. A queried column, a binding evaluation or a DEEP answer combines the words
  of each lane, and with them these pads.
+ _The folded message._ The first four folds weight the 16 words of a group by values that sum to
  one. So each word of $vb(g)$ is the folded data plus the pad of its group or of its block: every
  word of $vb(g)$ that holds data holds a pad. The folded word of a home group carries its
  independent pad: that pad sits in the last lane, whose weight is the product of the four fold
  challenges, and the verifier rejects a zero among them (Step 7).
+ _The final message._ Each final-message word folds one block, so it carries the block's pad or a
  combination of its 16 group pads. No two blocks share a pad.
These are the properties the placement is built for. Each one treats a single kind of disclosed
value. Whether all the disclosed values of one proof together still carry enough pads depends on
that proof's challenges and query positions, so the prover checks it before it returns the proof
(@rem-check). A hiding argument across both BEEP levels that needs no such check is open (issues
#link("https://github.com/zakura-core/common/issues/1283")[\#1283],
#link("https://github.com/zakura-core/common/issues/1386")[\#1386]).

_No seed._ The placement depends only on the key: the number of pads, the block size $16 s$ and the
number of data words. So the prover sends no seed in Step 1. The binding points hash $R_0$, the
opening parameters and the number of data words, which already fix the placement, so the prover
cannot change the placement after seeing them. The pads themselves are fresh randomness that
stays secret.

_The budget._ Each disclosed value uses up some of the randomness of the pads. So preprocessing
requires the number of disclosed values, plus 16 for @rem-unsalted, to be at most the number of
pads that the key places: the 1,280 reserved pads, the 112 independent pads and one pad for each
home in use, 2,774 in all for the 2×2 payment. A home that holds zero does not count. The copied
pads must also fit in the 1,680 homes.

_Salts._ The salts of the Merkle leaves come from a separate secret seed for each tree. The prover
reveals the salt of a column only when it opens that column.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let cw = 0.6
    let rh = 0.3
    let G = 16
    let dataf = fp-fill.mix(fb-fill)
    // The columns drawn, not to scale: two reserved blocks, three blocks of home groups, three
    // blocks with a pad per group, a gap, two blocks with a pad per block, and the zero suffix.
    let cols = ("res", "res", "home", "home", "home", "group", "group", "group", "gap", "block", "block", "zero")
    let ncols = cols.len()
    let ctr(c, g) = (c * cw + cw / 2, -g * rh - rh / 2)
    for (c, kind) in cols.enumerate() {
      if kind == "gap" {
        content((c * cw + cw / 2, -G * rh / 2), small[$dots.c$])
        continue
      }
      for g in range(G) {
        let y = -g * rh
        let fill = if kind == "res" { maskred.lighten(70%) } else if kind == "home" { maskred.lighten(88%) } else if kind == "zero" { white } else if c == 5 and g < 11 { luma(200) } else { dataf }
        rect((c * cw, y), (c * cw + cw, y - rh), fill: fill, stroke: 0.2pt + luma(150))
        // The last slot of a home group holds an independent pad.
        if kind == "home" { rect((c * cw + cw - 0.12, y), (c * cw + cw, y - rh), fill: maskred.lighten(55%), stroke: none) }
        // Each group of blocks 12 to 87 has a pad of its own.
        if kind == "group" { circle(ctr(c, g), radius: 0.045, fill: maskred, stroke: none) }
      }
      // Each later block has one pad for all its words.
      if kind == "block" {
        line((c * cw + cw / 2, -0.12), (c * cw + cw / 2, -G * rh + 0.12), stroke: 1.2pt + maskred.lighten(40%))
      }
    }
    // Column labels.
    content((cw, 0.3), tiny[#mask[reserved]])
    content((3.5 * cw, 0.3), tiny[#mask[homes]])
    content((6.5 * cw, 0.3), tiny[per group])
    content((10 * cw, 0.3), tiny[per block])
    for (x, lab) in ((cw, [0–4]), (3.5 * cw, [5–11]), (6.5 * cw, [12–87]), (10 * cw, [88 on]), (11.5 * cw, [zeros])) {
      content((x, -G * rh - 0.25), tiny[#lab])
    }
    content((-0.12, -G * rh - 0.25), tiny[blocks], anchor: "east")
    content((-0.12, -rh / 2), tiny[group 0], anchor: "east")
    content((-0.12, -G * rh + rh / 2), tiny[group 15], anchor: "east")
    content((ncols * cw / 2, -G * rh - 0.7), small[one column = one block = one final-message word])
    // Copies of home pads into the data.
    for (hc, hg, dc, dg) in ((2, 12, 5, 14), (3, 6, 7, 8), (4, 1, 9, 3)) {
      circle((hc * cw + 0.16, -hg * rh - rh / 2), radius: 0.06, fill: maskred, stroke: none)
      line((hc * cw + 0.16, -hg * rh - rh / 2), ctr(dc, dg), mark: (end: ">"), stroke: 0.6pt + maskred)
    }
    content((ncols * cw + 0.35, 0.0), block(width: 7.6cm, small[
      #set par(leading: 0.85em, justify: false)
      a column is one block of 256 words, a row \
      #h(0.8em) one group of 16 words \
      reserved pads are never copied \
      a home holds a pad that data words copy; \
      #h(0.8em) the dark slot is an independent pad \
      blocks 12–87: each group adds its own pad \
      #h(0.8em) to its 16 words \
      later blocks: one pad for all 256 words \
      the fillers (gray) are masked like data \
      weight at a home = sum of its copies' weights
    ]), anchor: "north-west")
  }),
  caption: [The fixed placement for $s = 16$, not to scale. The message is drawn in blocks of 256
    words, one block per column, so that a row is a group of 16 words, which the first four folds
    turn into one word of $vb(g)$, and a column gives one word of the final message. The first
    1,280 pads are reserved. Each later pad group holds 15 homes and one independent pad. Every
    group of blocks 12 to 87, and every later block, adds the pad of one home to all its words.],
) <fig-placement>

#remark[Zero suffix, #pr(1082), #pr(1382)][The basic layout puts the data in the last blocks of the
  domain, so every lane may have full degree. The implementation moves complete masked blocks next
  to the pads and leaves a zero suffix, so that the blocks of @fig-pads read pads, fillers, data
  and then zeros. Each lane then has a smaller degree bound,
  the occupied prefix, which shrinks by the fold factor at each level. The prover sends only the
  occupied prefix of the final message, and the verifier restores the zeros before the inner
  product check. With explicit Johnson slacks $2^(-a)$ and $2^(-b)$ at the two levels, the query
  counts use the occupied prefix per lane and a budget of $128 + 1 - w$ bits. For the 2×2 Bonsai
  payment the prover sends 254 of 256 final words and the zero suffix has 512 words. Since
  #pr(1382) the transcript also binds a compact description of the weights before the first BEEP
  challenge: the packed equality point, the trace map, the mask coefficient tail and the occupied
  word count. Whether the zero suffix enforces the claimed degree bound through folding and
  verification is an open item of issue #link("https://github.com/zakura-core/common/issues/1283")[\#1283].] <rem-suffix>

#remark[No salts in the first tree, #pr(1072)][In the basic protocol the leaves of both Merkle
  trees hash a fresh salt with the column, so the hashes of unopened columns reveal nothing. The
  implementation drops the salts of the first tree and lets the compact pads hide the unopened
  columns. This saves one salt per first-level query, about 1.2 KB per payment. Preprocessing then
  sets aside 16 more pad words, the size of one first-tree column, on top of the disclosed values. The
  second tree keeps its salts, since the argument does not carry over to it. Hiding for the
  unsalted tree is the first open item of issue
  #link("https://github.com/zakura-core/common/issues/1283")[\#1283].] <rem-unsalted>

#remark[Number of pads, #pr(1126)][The deployed keys use 3,072 pads, raised from 2,048, which
  leaves more of the disclosure budget unspent. When #pr(1126) merged, the 10×2 key switch validity
  opening, the one with the least room, disclosed 1,806 values; #pr(1148) brought it to 1,580. The
  pads sit inside each key's power-of-two domain, so the codewords and trees keep their size unless
  the data and pads cross a power of two. The 1,280 reserved pads of @sec-opening-mask need the
  larger pool: they do not fit in 2,048 (issue
  #link("https://github.com/zakura-core/common/issues/1224")[\#1224]).] <rem-pads>

#remark[Fixed placement, #pr(1431)][Until #pr(1431) the keys placed the pads with a public seed.
  The prover drew a 32-byte _masking seed_ at random and sent it after $R_0$, and the binding
  points and the transcript hashed it. A stream expanded from the seed picked for each data word
  $i$ a pad #mask[$P_(pi(i))$] and a nonzero multiplier $c_i$. The prover committed to
  $M_i + c_i #mask[$P_(pi(i))$]$, and the verifier put $sum_(i : pi(i) = pi) c_i v_i$ at each pad
  position $pi$. The stream was long: 2,408,448 bytes per masking pass for the 5×5 payment, read
  by the prover and again by the verifier (issues
  #link("https://github.com/zakura-core/common/issues/1385")[\#1385],
  #link("https://github.com/zakura-core/common/issues/1386")[\#1386]). The fixed placement drops
  the seed, the stream and the multipliers, so the proof is 32 bytes shorter. It also keeps the
  first 1,280 pads out of the copies, which the seeded placement did not (issue
  #link("https://github.com/zakura-core/common/issues/1224")[\#1224]). A proof made under one
  placement does not verify under the other.] <rem-fixed>

#remark[Public check, #pr(1489)][The placement fixes which pad each word gets. The linear
  functions that a proof discloses also depend on its challenges and query positions, and the
  placement alone does not guarantee that together they keep enough pads for every such choice.
  So the prover checks each proof before it returns it. At the first level it tests that the
  disclosed functions are independent on the reserved pads. At the second level it tests
  independence on the words before the block pads, the first 88 words of each lane of the second
  code. A message that ends before block 88 has no block pads, and the first test is enough for
  it. The check also rejects a zero fold challenge or batching weight. It reads only public
  values: the challenges, the query positions and the opening weights. When it fails, the prover
  starts the proof again with fresh randomness, and it gives up after 16 attempts. The verifier
  does not run the check, so the verifier and the proof format do not change. A closely related
  placement for the signed Recovery keys has a machine-checked zero-knowledge argument for a prover
  that runs such a check (#link("https://github.com/zcash/pqzcash/pull/100")[zcash/pqzcash\#100], a
  draft). Issue #link("https://github.com/zakura-core/common/issues/1386")[\#1386] reports a
  formalization for this placement: under its hypotheses, one checked attempt of the interactive
  protocol hides the data across both levels, and an attempt fails the check with probability at
  most 727 per million for the 2×2 payment and 161 per million for the 5×5.] <rem-check>

// Sections 5 and 6 and the bibliography: reproduced from the whitepaper. Only the pad budget
// of Step 7 follows the fixed placement.
#pagebreak(weak: true)
= The instantiation <sec-instantiation>
#dec28[Signed Recovery in @tab-keys is the spending-key reference circuit. For payments the input
  addresses fix the authorization method. The circuit checks a spending key or a Bonsai signature
  over the transaction digest and a range covering all the JoinSplit's inputs. The position of its
  first input among all Ironwood inputs is public. The authorization method, Bonsai public key,
  signature and range stay private. Both circuits derive nullifiers and output commitments and
  expose the signed balance. The application verifier rejects duplicate nullifiers within a
  JoinSplit.]

#[
  #show figure.caption: it => { fig-anchor(it); dec28[*#it.supplement #it.counter.display():* #it.body] }
  #figure(placement: bottom,
    dec28(text(size: 10pt, table(
      columns: (auto, 1fr, 1fr, 1fr, 1fr),
      align: (left, right, right, right, right),
      inset: (x: 4pt, top: 2.4pt, bottom: 4.4pt),
      table.hline(stroke: 0.8pt),
      [Parameter], [Recovery 2×2], [Recovery 5×5], [Bonsai 2×2], [Bonsai 5×5],
      table.hline(stroke: 0.5pt),
      [Witness bits before masks], [3,792,238], [8,686,201], [7,730,356], [12,649,949],
      [Slots, $S$], [82,203], [180,480], [84,882], [182,585],
      [#h(0.6em) of 254 or 255 bits], [8,164], [18,580], [8,191], [18,607],
      [#h(0.6em) of 32 or 64 bits], [3,326], [3,428], [3,351], [3,074],
      [#h(0.6em) of one bit], [66,955], [151,759], [69,379], [154,169],
      [Equations, $J$], [21,880], [49,014], [21,941], [48,913],
      [#h(0.6em) linear], [4,204], [8,043], [4,259], [7,936],
      [Sinsemilla lookups], [487], [1,141], [487], [1,141],
      [Binary gates, $G$], [1,459,810], [3,563,731], [5,326,008], [7,441,293],
      [#h(0.6em) with a product], [1,322,120], [3,390,281], [4,504,398], [6,592,547],
      [Temporary products], [0], [0], [3,146,048], [3,146,048],
      [Bit equalities, $|E|$], [16,796], [36,566], [18,614], [38,384],
      [Public cells, $I$], [10], [16], [11], [17],
      table.hline(stroke: 0.5pt),
      [Grid exponents $n, log ell_1, log ell_2$], [22, 16, 6], [24, 16, 8], [23, 16, 7], [24, 16, 8],
      [Arithmetic / total columns], [37/64], [79/256], [37/128], [79/256],
      [Slot digits of up to 20 bits], [190,467], [414,420], [193,564], [415,792],
      [Bridge bound $B$], [$2^58$], [$2^59$], [$2^58$], [$2^59$],
      [Column folds $mu_(j, c)$], [74], [158], [74], [158],
      [Pallas pads], [143], [153], [143], [153],
      [Pads in $#Fq2$], [44], [48], [46], [48],
      [Integer pads], [105], [189], [105], [189],
      [Binary mask words], [869], [943], [960], [996],
      table.hline(stroke: 0.5pt),
      [Data words], [30,916], [69,332], [61,776], [100,352],
      [Domain words], [65,536], [131,072], [65,536], [131,072],
      [Final words sent / total], [266/512], [566/1,024], [254/256], [404/512],
      [Queries in the two trees], [32, 25], [33, 26], [37, 28], [36, 27],
      table.hline(stroke: 0.8pt),
    ))),
    caption: [Signed Recovery and Bonsai payment keys for two or five inputs and outputs.],
  ) <tab-keys>
]

#para[#dec14[The relation.]] #dec28[Consider the 2×2 Bonsai payment. Of its 21,941 equations, 4,259
  are linear, 7,455 involve products of up to five factors, and 9,253 check bit products. The
  remaining 974 check the two coordinates of each of 487 Sinsemilla lookups. The 3,146,048
  temporary products in the binary circuit add a sumcheck layer without taking up witness bits.]

#dec28[All 128 columns share one commitment. Only the first 37 enter the arithmetic checks.
  The witness count in @tab-keys includes padding up to the first binary-only column. The first
  60,816 data words pack the witness and arithmetic pads. The remaining 960 hold the masks for GKR,
  the binary circuit, the opening sumcheck and ring switching.]

#v(0.4em)
#para[#dec14[The hashes are arithmetized over $bb(Z)$ and $bb(F)_2$.]] #dec14[BLAKE2b and BLAKE2s
  consist of XORs, rotations and additions modulo $2^w$ of words of $w$ bits, with $w = 64$ and
  $w = 32$ respectively. XORs and rotations are affine over $bb(F)_2$. For an addition of three
  words the circuit can check the carries with binary gates or use a single equation on slots,]
#dec14(unnumbered[$
  a + a' + a'' = c + 2^w dot e, quad 0 <= c < 2^w, quad 0 <= e < 4.
$])
#dec14[The equation holds in $bb(F)_p$ if and only if it holds in $bb(Z)$, as its terms are
  small.] #dec28[The 2×2 payment uses 1,400 such equations for BLAKE2b. The 5×5 payment uses
  1,236.]

#dec28[The Ironwood note tree uses BLAKE2s-256 with personalization `ZcashIRW`. A leaf
  hashes the 32-byte encodings of `cmx` and `rho` in that order. Each node's salt encodes its layer
  and leftmost leaf position as two little-endian 32-bit integers. Leaves use layer 255 and parents
  use layers 0 through 31. A parent hashes the left digest alone if the right child is absent. For
  each nonzero input the circuit checks the computed root against the public anchor. This tree is
  separate from the two BEEP trees.]

#v(0.4em)
#para[#dec14[Steps 2 to 6.]] #dec28[The Pallas gate sumcheck takes 15 rounds for two inputs and 17
  for five. The bit sumcheck and the binary opening sumcheck each take $n$ rounds. In the 2×2
  payment, the 193,564 slot digits give $B = 2^58$. The 37 arithmetic columns give
  $2 dot 37 = 74$ column folds of $64 + 16 = 80$ bits each. GKR uses one layer to join the branches
  and 16 more to reach the leaves. Step 5 takes 23 rounds for the ordinary products and 22 for the
  temporary ones.]

#dec28[The prover supplies 10 bits of proof of work for the initial equation batch, each
  round of the Pallas gate and fp64 bit sumchecks, the projection and the final Pallas batch. A
  block of $k > 0$ GKR, binary sumcheck or ring switch challenges costs $ceil(log_2 (3 k))$ bits.
  Sampling the primes, weighting the bit equalities and batching the GKR and circuit claims need no
  extra nonce.]

#v(0.4em)
#para[#dec14[Step 7.]] #dec28[The domain is the smallest power of two covering both the packed
  grid and the data plus 3,072 pads. For signed Recovery 2×2, the grid takes 32,768 words. The data
  and pads need 33,988, so the domain has 65,536 words, just as for the 2×2 payment.]

#dec28[Both BEEP trees use BLAKE2s-256. The first has unsalted leaves and a 16× fold. A
  query supplies all 16 words. The second fold factor $s$ is 8 for signed Recovery and 16 for
  payments. Each query supplies $s - 1$ words and a 32-byte leaf salt from a keyed BLAKE2Xs stream.
  The verifier recovers the lane with the first nonzero fold weight from the final message.]

#dec28[For the 2×2 payment, 61,776 data words and 176 leading fillers occupy 242 blocks of
  256 words. The compact pads add 12 blocks. The prover sends 254 of the 256 final words. The
  verifier restores the last two as zeros. With 37 and 28 distinct rows queried, BEEP discloses
  1,372 field values. Preprocessing reserves another 16 words for one closed row of the unsalted
  tree. The total must fit within the pads that the key places, 2,774 of the 3,072 here
  (@sec-opening-mask).]

#pagebreak(weak: true)
= Measurements and status <sec-measurements>
#dec28[@tab-bench shows timings and proof sizes for Ironwood payments with Hinoki #c("hinoki"). We ran
  the release benchmark on an Apple M3 Pro with 12 Rayon workers. For each size we reused the
  compiled key, witness and Bonsai authorization for one warm-up and 30 measured proofs. Proving
  includes serialization. Verification includes decoding.]

#[
  #show figure.caption: it => { fig-anchor(it); dec28[*#it.supplement #it.counter.display():* #it.body] }
  #figure(placement: none,
    dec28(table(
      columns: 4,
      align: (left, right, right, right),
      inset: (x: 6pt, top: 4pt, bottom: 6pt),
      table.hline(stroke: 0.8pt),
      [Payment], [Median proving], [Median decoding and verification], [Mean proof size],
      table.hline(stroke: 0.5pt),
      [2×2], [235.0 ms], [39.1 ms], [68.3 kB],
      table.hline(stroke: 0.3pt + luma(180)),
      [5×5], [334.6 ms], [60.0 ms], [73.3 kB],
      table.hline(stroke: 0.8pt),
    )),
    caption: [Bonsai payments on Ironwood. One kB is 1,000 bytes.],
  ) <tab-bench>
]

#dec28[For a fixed key, only the number of Merkle siblings changes the proof length. The sampled
  positions determine how many branches of the authentication paths are shared.]


The verifier is not succinct, since computing $vb(W)$, $MLE[vb(K)](vb(r))$,
$MLE[vb(z)](vb(r)')$ and $vb(v)$ takes time linear in the size of the circuit.

#dec28[The four keys in @tab-keys use nominal code rates 1/64 and 1/256, with 18 bits of
  proof of work for each query batch. For $R$ rows and $d$ occupied words per lane, the agreement
  threshold is $ceil(sqrt(R d)) + ceil(R epsilon)$ rows. The slack $epsilon$ is $2^(-14)$ in the
  first stage and $2^(-10)$ in the second. BEEP uses a 128-bit target per round. It does not
  establish a security level for the protocol as a whole.]

#show heading.where(level: 1): it => it
#heading(numbering: none)[Bibliography]
#{
  set par(first-line-indent: 0em, justify: true)
  grid(
    columns: (auto, 1fr),
    column-gutter: 1em,
    row-gutter: 0.65em,
    ..bib-order.map(k => {
      let (key, body) = bib.at(k)
      ([#metadata(k) #label("bib-" + k)\[#key\]], body)
    }).flatten()
  )
}
