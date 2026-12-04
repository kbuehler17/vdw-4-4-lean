# W(4,4) = 35 in Lean

A Lean 4 proof that the two-colour van der Waerden number `W(4,4)` (called `W(2;4,4)` in the literature) is 35.
Colour the numbers `1..N` red or blue. It is the least `N` for which every colouring has a red or a blue 4-term
arithmetic progression. In the `formal-conjectures` notation this is `Green14.W 4 4 = 35`.

- `Challenge.lean`: the statement (with `sorry`), using the same definitions as `Green14` in
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- `Solution.lean`: the proved statement. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`.
- `VdW44/`: the proof. `Base` is the search procedure and its soundness lemma, `L0`-`L6` hold the 38 leaves of the
  search tree (each closed by `decide +kernel`), `Root` stitches them into the full tree (20,351 nodes),
  and `Main` turns that into `W 4 4 = 35`. `AP` is a copy of the arithmetic-progression library from formal-conjectures.

Lower bound: an explicit 2-colouring of `1..34` with no monochromatic 4-term progression.
Known result: Chvátal, "Some unknown van der Waerden numbers" (1970), found by computer search at the University of New Brunswick (p. 31, Google Books snippet view).

Written with AI assistance (an AI agent via Instinct, operated by @Kbuehler17).
Build: `lake exe cache get && lake build` (Lean v4.35.0-rc2).
