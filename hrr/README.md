# Hirzebruch–Riemann–Roch and the index theorem

This optional Lean package proves [Hirzebruch–Riemann–Roch and Noether's formula](../MainTheorems.md#hirzebruchriemannroch-and-noethers-formula) using the global Atiyah–Singer index theorem. It depends on the [core](../README.md). Importing `ComplexGeometry` alone does not compile the index library.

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
import ComplexGeometryHRR

#check ComplexGeometry.hirzebruchRiemannRoch
#check ComplexGeometry.hirzebruchRiemannRoch_sum
#check ComplexGeometry.noether_formula
#check ComplexGeometry.IsK3Surface.eulerChar_eq_twentyFour
#check ComplexGeometry.IsEnriquesSurface.secondBetti_eq_ten
~~~

For Riemann–Roch alone, use `import ComplexGeometryHRR.NumericalHRR`. This narrower import avoids the surface formulas.

### Inputs and conventions

For [numerical Riemann–Roch](ComplexGeometryHRR/NumericalHRR.lean) supply an $\mathcal O_X$-module `N` and a proof of `HolomorphicModule.HasLocalFrames N r`. The model and manifold live in `Type` and the sheaf in `SheafOfModules.{0}`. The rank `r` is fixed across components. Rank zero and dimension zero are allowed. [Examples](ComplexGeometryHRR/NumericalHRRExamples.lean) also cover additivity in short exact sequences. The [hyperplane line test](Tests/HRR.lean) obtains $2$ on the Riemann sphere by comparing with the curve formula.

The [characteristic number](ComplexGeometryHRR/SheafCharacteristicNumber.lean) uses the bundle recovered from the local frames. A [comparison](ComplexGeometryHRR/ActualBundleHRR.lean) identifies the coefficient class for a given holomorphic bundle presentation. The proof uses the index of the Dolbeault operator with its formal adjoint.

- The [complex orientation](ComplexGeometryHRR/HolomorphicOrientation.lean) uses [consecutive real and imaginary parts](ComplexGeometryHRR/InterleavedBasis.lean). In dimension two the [comparison with the core](ComplexGeometryHRR/SurfaceOrientationComparison.lean) identifies the fundamental classes and the integral of two first Chern classes with the surface intersection number. On a compact connected curve, [`integral_line_degree`](ComplexGeometryHRR/CurveConvention.lean) shows that the integral of the first Chern class is the degree. It uses the negative of TauCeti's homological orientation, whose fundamental class is [`curveFundamentalClass`](../ComplexGeometry/Topology/Orientation/Curve/CurveFundamentalClass.lean).
- On a complex line the Thom class evaluates to $+1$ on the [positive triangle](vendor/AtiyahSinger/Topology/ComplexOrientationClass.lean) with vertices $-1-i,1,i$. For a line cocycle `L`, [`index_chern_euler` and `index_chern_lift`](ComplexGeometryHRR/LineConvention.lean) compare conventions. The index library's first Chern class is `-L.eulerClass` and, under the stated topological hypotheses, `L.firstChernLift`.

### Noether's formula on a surface

For a compact Hausdorff complex surface `X`, let `d` witness that the complex dimension is two. The [topological Euler characteristic](../ComplexGeometry/Topology/Betti/Euler.lean) is the alternating sum of the Betti numbers. [Noether's formula](ComplexGeometryHRR/NoetherFormula.lean) expresses it in terms of the structure sheaf and the self-intersection of the canonical bundle.

~~~lean
module
import ComplexGeometryHRR

open ComplexGeometry
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

example [T2Space X] [CompactSpace X] (d : Module.finrank ℂ E = 2) :
    topologicalEulerChar X = 12 * structureEulerChar E X - canonicalSquare X d :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (noether_formula X d))

example [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : Module.finrank ℂ E = 2) :
    ((bettiNumber X 2).toNat : ℤ) =
      12 * structureEulerChar E X - canonicalSquare X d - 2 + 2 * ((firstBettiNumber X).toNat : ℤ) := by
  have h := noether_formula X d
  rw [surface_eulerChar d] at h
  omega

example (h : IsK3Surface E X) : topologicalEulerChar X = 24 :=
  h.eulerChar_eq_twentyFour

example (h : IsEnriquesSurface E X) : topologicalEulerChar X = 12 :=
  h.eulerChar_eq_twelve
~~~

The first example allows disconnected surfaces. For a connected surface the second example uses $e(X)=2-2b_1(X)+b_2(X)$ to compute the second Betti number. The dimension proof `d` supplies finite dimensionality in both examples. In the last two examples, `h` supplies the surface conditions, including the dimension. If you already have a `TauCeti.FiniteCWType X` instance, use `rw [topologicalEulerChar_eq_eulerChar]` to recover the formula in terms of `TauCeti.eulerChar X`.

### Threefolds

On a compact complex threefold [`threefold_riemannRoch_sheaf`](ComplexGeometryHRR/ThreefoldRiemannRoch.lean) expresses the Euler characteristic of a locally free sheaf by Chern numbers. There are separate formulas for the [structure sheaf](ComplexGeometryHRR/ChernNumber.lean), a [line bundle](ComplexGeometryHRR/ThreefoldLine.lean) and the [twisted tangent sheaf](ComplexGeometryHRR/ThreefoldTangent.lean). Supply linear coordinates `e : E ≃L[ℂ] (Fin 3 → ℂ)` on the model space. The [guide](../MainTheorems.md#hirzebruchriemannroch-and-noethers-formula) states the formulas. The integral and the Chern classes in them do not depend on the choice of `e`.

~~~lean
import ComplexGeometryHRR

#check IndexInterop.structureEulerChar_threefold
#check IndexInterop.threefold_riemannRoch_sheaf
#check IndexInterop.threefold_riemannRoch_line
#check IndexInterop.threefold_riemannRoch_twistedTangent
~~~

Products are taken in the ring `SingularEvenCohomology ℚ X`, and `evenIntegral E X e` integrates the component of top degree.

### The top Chern number

[`topChernNumber_eq_eulerChar`](ComplexGeometryHRR/TopChernNumber.lean) states $\int_X c_n(T_X)=e(X)$ on a compact complex manifold of any dimension $n$. The right side is `topologicalEulerChar X`, as in Noether’s formula. The index library and TauCeti orient $\mathbb C^n$ in the same way but choose generators of local homology that differ by a sign [`orientationSign`](ComplexGeometryHRR/OrientationSign.lean). In complex dimension $n\geq 1$ it is `orientationSign (2 * n - 1)`. Its [values](ComplexGeometryHRR/OrientationSignValues.lean) are $-1$ for $n=1$ and $1$ for $n=2$. It is not computed for $n\geq 3$. The Euler classes and the fundamental classes both change by it, so it cancels.

~~~lean
import ComplexGeometryHRR

#check IndexInterop.topChernNumber_eq_eulerChar
#check IndexInterop.evenIntegral_eq_of_coordinates
#check IndexInterop.tangentChern_eq_of_coordinates
#check IndexInterop.sheafChern_eq_of_coordinates
~~~

### Chern forms of a connection

For a smooth complex linear connection on a smooth complex vector bundle over a compact Hausdorff manifold, [`deRhamSingular_connectionChernForm`](ComplexGeometryHRR/ChernWeil/ConnectionChernClass.lean) proves $[c_k(\nabla)]=c_k(E)$ for $k\geq 1$. The base can have any finite-dimensional real model. The comparison uses a Mathlib vector bundle with model fiber `EuclideanSpace ℂ (Fin r)`. The [forms and determinant formula](../MainTheorems.md#chern-forms-of-a-connection) allow any finite-dimensional model fiber with a Hermitian inner product.

For a complex vector bundle of rank $r$ over a paracompact Hausdorff space, `integralChernClass r E k` gives the integral Chern class. Both the class and period comparisons now take `cov hc hk` as arguments. To use a specific continuous Hermitian metric `h`, rewrite the result with `integralChernClass_eq_chernClass r E h k`.

The two connections below give the same class. Each side of the equality rewrites to the image of `integralChernClass r E k` in complex cohomology.

~~~lean
module
import ComplexGeometryHRR

open Bundle IndexInterop.ChernWeil
open scoped Bundle ContDiff Manifold

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M]

variable {r : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin r)

example {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace V E)]
    [FiberBundle V E]
    [VectorBundle ℂ V E]
    [VectorBundle ℝ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, F)]
    (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ, F) V E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative cov₂ ∞]
    (h₁ : IsComplexLinear cov₁) (h₂ : IsComplexLinear cov₂) {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular F M (2 * k) (Submodule.Quotient.mk (connectionChernForm cov₁ h₁ k)) =
    deRhamSingular F M (2 * k) (Submodule.Quotient.mk (connectionChernForm cov₂ h₂ k)) :=
  (deRhamSingular_connectionChernForm cov₁ h₁ hk).trans
    (deRhamSingular_connectionChernForm cov₂ h₂ hk).symm
~~~

For a holomorphic line bundle, [`period_weight_form`](ComplexGeometryHRR/ChernWeil/LineClass.lean) gives the periods of the curvature form of a metric, and [`exists_firstChern_iff_mem_hodgePiece`](ComplexGeometryHRR/ChernWeil/ChernType.lean) characterizes the first Chern classes of holomorphic line bundles on a compact connected complex manifold as the integral classes of type $(1,1)$. The norms and the real bundle structure on the fibers of a line bundle are scoped instances, so use `open scoped IndexInterop.ChernWeil`.

### The index theorem alone

~~~lean
import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem

#check AtiyahSinger.DifferentialOperator.index_eq_base_characteristic_number
#check AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
~~~

The [differential operator theorem](vendor/AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean) identifies the analytic index of an elliptic differential operator with a rational characteristic number on the base. It uses the operator's principal symbol. The hypotheses include a compact smooth manifold without boundary, a homological orientation, smooth complex bundles, a smooth tangent metric, a continuous Hermitian metric on the complexified tangent bundle, a smooth positive measure and a quantization presentation. The orientation is used both in fiber integration and in the integral on the base. The sign is $(-1)^{n(n+1)/2}$ in real dimension $n$. The [four-dimensional example](Tests/Index.lean) specializes the formula and checks the positive sign.

The atlas theorem takes a smooth homogeneous representative of the principal symbol off zero, an identification with the principal symbol class and a proof of ellipticity. The [exterior Thom class](vendor/AtiyahSinger/Topology/ExteriorParityThomClass.lean) is also available.

## Check the package

From the repository root, with Python 3.11 or later, run

~~~sh
python3 -I hrr/check.py --cache
~~~

Only Mathlib has a downloadable cache in this command. The initial index build can take several hours. A subsequent `python3 -I hrr/check.py` reuses Lake's local build. The script groups the larger targets to keep independent, memory-intensive proofs apart. It defaults to three Lake workers. The library sets one Lean thread per module to control peak memory. Set `LEAN_NUM_THREADS=1` before the command to build one module at a time.

The script checks the inherited pins and source inventory, then runs the [index](Tests/Index.lean) and [combined](Tests/HRR.lean) axiom checks. They match the loaded modules against the sources and check each declaration's transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. In `hrr/`, plain `lake build` targets the index alone. Use `lake build ComplexGeometryHRR` for the Riemann–Roch entry point.

[CI](../.github/workflows/check.yml) checks both packages on code changes. It first tries the restored index when time permits. If the index needs rebuilding, three jobs share the work and the last job checks both libraries against the current core.

See [source, license and reproduction instructions](../vendor/README.md#the-global-index-theorem) for the exact upstream revision and local changes.
