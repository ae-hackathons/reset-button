# The Reset Button · verification record

The stable Lean 4.35.0 build passed. Indago’s local checker reported 294 theorems and no rejections, but printed internal errors. Hosted verification remains pending.

The [original project](https://github.com/ae-hackathons/reset-button/tree/f7bc6ba05dafa40bcb7ef5c6bdb30b7b7709f818) pins Lean 4.35.0-rc4. Indago’s intake requires a stable version. The [stable package](indago-stable.zip) keeps all 45 Lean sources and the paper unchanged. It pins Lean and Mathlib 4.35.0 and includes the dependency lock, upstream attribution and license.

## Results

- Lake built the project with both toolchains. The seven main declarations, including `Cerny.Faster.decimal_reset`, depend only on `propext`, `Classical.choice` and `Quot.sound`.
- [Indago’s local checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) returned 294 theorem declarations in 45 modules. It reported no kernel rejections or nonstandard axioms. Lean also printed 25 internal errors about loose bound variables during the stable run. This prevents calling the full check a clean pass.
- A separate diagnostic run omitted statement and definition formatting and instance analysis. It returned the same theorem names, axioms and kernel outcomes without those errors. This narrower check cannot establish a match between the Lean statements and the paper.
- The JavaScript demo tests and an independent Python breadth-first search agreed on the example machines for 2 through 12 states. These examples do not establish the asymptotic bound.

## Reproduce the stable build

Extract the package into a fresh directory. Use the pinned toolchain and run the following commands there.

```sh
lake exe cache get
lake build Faster
lake env lean -DwarningAsError=true Faster.lean
node test.cjs
python3 -B demo.py
```

The ZIP includes a SHA256SUMS file. The ZIP itself has SHA-256 digest `303d864250c8a2397f1c8452969f3e8f8305c6f1f7e9acd3746f1b9386ad4229`.
