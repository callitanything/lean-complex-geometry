# The cohomological index theorem

This optional Lean package supplies the global Atiyah–Singer index theorem used in the study of complex geometry. The [core package](../README.md) has no dependency on this package. A Git checkout contains the sources for both. Importing `ComplexGeometry` alone does not compile the index library.

## Use the theorem

In a downstream `lakefile.toml`, use the full commit hash in place of `<commit>`. This dependency also makes the core at the same revision available.

~~~toml
[[require]]
name = "complex_geometry_hrr"
git = "https://github.com/callitanything/lean-complex-geometry"
rev = "<commit>"
subDir = "hrr"
~~~

Match [Lean](lean-toolchain) and the [Mathlib pin](../lakefile.toml). Run `lake update complex_geometry_hrr` and `lake exe cache get` in the downstream project, then build the module that uses the theorem. Avoid a second copy of `AtiyahSinger` on the Lean search path.

~~~lean
import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem

#check AtiyahSinger.DifferentialOperator.index_eq_base_characteristic_number
#check AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
~~~

The [differential operator theorem](vendor/AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean) identifies the analytic index of an elliptic differential operator with a rational characteristic number on the base. It uses the operator's principal symbol. The hypotheses include a compact smooth manifold without boundary, a homological orientation, smooth complex bundles, a smooth tangent metric, a continuous Hermitian metric on the complexified tangent bundle, a smooth positive measure and a quantization presentation. The orientation is used both in fiber integration and in the integral on the base. The sign is $(-1)^{n(n+1)/2}$ in real dimension $n$. The [four-dimensional example](Tests/Index.lean) specializes the formula and checks the positive sign.

The atlas theorem takes a smooth homogeneous representative of the principal symbol off zero, an identification with the principal symbol class and a proof of ellipticity. The [exterior Thom class](vendor/AtiyahSinger/Topology/ExteriorParityThomClass.lean) is also available. Applying the index theorem to the Dolbeault complex, identifying its symbol class and deriving Hirzebruch–Riemann–Roch and Noether's formula remain open tasks here.

## Check the package

From the repository root, with Python 3.11 or later, run

~~~sh
python3 -I hrr/check.py --cache
~~~

Only Mathlib has a downloadable cache in this command. The initial index build can take several hours. A subsequent `python3 -I hrr/check.py` reuses Lake's local build. The script groups the larger targets to keep independent, memory-intensive proofs apart. It defaults to three Lake workers. The library sets one Lean thread per module to control peak memory. Set `LEAN_NUM_THREADS=1` before the command to build one module at a time.

The check verifies the source inventory and the inherited dependency pins, builds the library and runs [the example and axiom checks](Tests/Index.lean). It matches the loaded modules to the vendored filenames and checks every declaration in those modules against the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The intermediate builds `--part 1` and `--part 2` let [CI](../.github/workflows/check.yml) carry the build between jobs. Only the final job runs the full check. A change to a core proof alone does not run the optional jobs.

See [source, license and reproduction instructions](../vendor/README.md#the-global-index-theorem) for the exact upstream revision and local changes.
