import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem
import AtiyahSinger.Topology.ExteriorParityThomClass
import ComplexGeometryHRR
import ComplexGeometryHRR.TangentSheafIso
import ComplexGeometryHRR.LineExamples
import ComplexGeometryHRR.NumericalHRRExamples
import ComplexGeometry
import ANNS.ChapterI.MonoUniversal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

section OneFormHRR

open CategoryTheory Module ComplexGeometry
open scoped ContDiff Manifold

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]

example : HolomorphicModule.HasLocalFrames (HolomorphicForm.moduleSheaf E X 1) (finrank ℂ E) :=
  HolomorphicForm.hasLocalFrames_one E X
example : (moduleEulerChar (HolomorphicForm.moduleSheaf E X 1) : ℚ) =
    chernCharacterToddNumber (HolomorphicForm.moduleSheaf E X 1) (HolomorphicForm.hasLocalFrames_one E X) :=
  hirzebruchRiemannRoch _ _
example : chernCharacterToddNumber (HolomorphicDeRham.cotangent E X)
      (HolomorphicDeRham.hasLocalFrames E X) =
    chernCharacterToddNumber (HolomorphicForm.moduleSheaf E X 1) (HolomorphicForm.hasLocalFrames_one E X) :=
  chernCharacterToddNumber_eq_of_iso _ _ _ ⟨HolomorphicForm.oneIso E X⟩
example (i : HolomorphicDeRham.cotangent E X ≅ HolomorphicForm.moduleSheaf E X 1) :
    chernCharacterToddNumber (HolomorphicDeRham.cotangent E X)
      (HolomorphicDeRham.hasLocalFrames E X) =
    chernCharacterToddNumber (HolomorphicForm.moduleSheaf E X 1) (HolomorphicForm.hasLocalFrames_one E X) :=
  chernCharacterToddNumber_eq_of_iso _ _ _ ⟨i⟩

example (N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {r s : ℕ}
    (hf : HolomorphicModule.HasLocalFrames N r) (hp : HolomorphicModule.HasLocalFrames P s)
    (h : Nonempty (N ≅ P)) :
    chernCharacterToddNumber N hf = chernCharacterToddNumber P hp :=
  chernCharacterToddNumber_eq_of_iso N hf hp h

end OneFormHRR

section LineComparisonAssumptions

open Bundle ComplexGeometry ComplexGeometry.Singular IndexInterop AtiyahSinger

variable {X : Type} [TopologicalSpace X] {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  (L : LineCocycle E X ι) [T2Space X] [ConnectedSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]

example : indexChern L = (-lineSign) • L.firstChernLift := cocycle_chern L
example : indexChern L = L.firstChernLift := index_chern_lift L

section ExistingParacompact
variable [ParacompactSpace X]
example : indexChern L = L.firstChernLift := index_chern_lift L
end ExistingParacompact
end LineComparisonAssumptions

/-! The characteristic number of the hyperplane line on the Riemann sphere.
Compare with the separate calculation by divisors and the genus. -/

open ComplexGeometry in
open scoped RiemannSphere in
example :
    chernCharacterToddNumber RiemannSphere.hyperplane.moduleSheaf
      RiemannSphere.hyperplane.hasLocalFrames = 2 := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere _).mpr ⟨Diffeomorph.refl _ _ _⟩
  rw [← hirzebruchRiemannRoch]
  change (RiemannSphere.hyperplane.holomorphicEulerChar : ℚ) = 2
  rw [LineCocycle.holomorphicEulerChar_curve, RiemannSphere.degree_hyperplane, hg]
  norm_num

/-! The formula for threefolds in cases with a separate answer: rank zero, a sheaf of rank one
with first Chern class zero, topologically trivial line bundles, and the numbers of projective
three-space. -/

section Threefold

open ComplexGeometry ComplexGeometry.ANNSComparison IndexInterop
open scoped ContDiff Manifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  (e : E ≃L[ℂ] (Fin 3 → ℂ)) (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example (hf : HolomorphicModule.HasLocalFrames N 0) : moduleEulerChar N = 0 := by
  have hc (k : ℕ) (hk : 0 < k) : sheafChernInCoordinates E X e N hf k = 0 := bundleChern_eq_zero _ hk
  have d : Module.finrank ℂ E = 3 := e.toLinearEquiv.finrank_eq.trans (by simp)
  have h := threefold_riemannRoch_sheaf E X d N hf
  rw [evenIntegral_eq_inCoordinates E X e] at h
  simp only [tangentChern_eq_inCoordinates E X e, sheafChern_eq_inCoordinates E X N hf e] at h
  rw [hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num)] at h
  have h0 : 24 * (moduleEulerChar N : ℚ) = 0 := by
    refine h.trans ((congrArg (evenIntegralInCoordinates E X e) ?_).trans (map_zero _))
    push_cast
    ring
  exact_mod_cast (mul_eq_zero.mp h0).resolve_left (by norm_num)

example (hf : HolomorphicModule.HasLocalFrames N 1) (hc : sheafChernInCoordinates E X e N hf 1 = 0) :
    moduleEulerChar N = structureEulerChar E X := by
  have h := threefold_riemannRoch_rankOne E X N hf e _ (framedBundleIso E X e N hf)
  change bundleChern _ 1 = 0 at hc
  rw [hc] at h
  have h1 : 24 * (moduleEulerChar N : ℚ) = 24 * (structureEulerChar E X : ℚ) := by
    refine h.trans ((congrArg (evenIntegralInCoordinates E X e) ?_).trans
      (threefold_riemannRoch_structure E X e).symm)
    ring
  exact_mod_cast mul_left_cancel₀ (by norm_num : (24 : ℚ) ≠ 0) h1

-- A topologically trivial line bundle has the Euler characteristic of the structure sheaf.
example [ConnectedSpace X] {ι : Type*} (L : LineCocycle E X ι) (hL : L.IsContinuouslyTrivial) :
    L.holomorphicEulerChar = structureEulerChar E X := by
  have d : Module.finrank ℂ E = 3 := e.toLinearEquiv.finrank_eq.trans (by simp)
  have h := threefold_riemannRoch_line E X d L
  rw [evenIntegral_eq_inCoordinates E X e] at h
  simp only [tangentChern_eq_inCoordinates E X e] at h
  rw [lineChern_eq_zero E X L hL] at h
  have h1 : 24 * (L.holomorphicEulerChar : ℚ) = 24 * (structureEulerChar E X : ℚ) := by
    refine h.trans ((congrArg (evenIntegralInCoordinates E X e) ?_).trans
      (threefold_riemannRoch_structure E X e).symm)
    ring
  exact_mod_cast mul_left_cancel₀ (by norm_num : (24 : ℚ) ≠ 0) h1

-- The coefficients of the two twisted formulas on projective three-space, where `t₁ = 4h`,
-- `t₂ = 6h²`, `t₃ = 4h³` and `ℓ = kh`: the binomial count of polynomials, and the Euler
-- sequence, which gives `χ(T(k)) = 4 χ(O(k + 1)) - χ(O(k))`. Only the numbers are compared.
example (k : ℚ) : 4 * k ^ 3 + 6 * 4 * k ^ 2 + 2 * (4 ^ 2 + 6) * k + 4 * 6 =
    4 * ((k + 1) * (k + 2) * (k + 3)) := by ring
example (k : ℚ) : 12 * k ^ 3 + 30 * 4 * k ^ 2 + (30 * 4 ^ 2 - 18 * 6) * k + 12 * 4 ^ 3 -
    19 * (4 * 6) + 12 * 4 =
      4 * (4 * ((k + 2) * (k + 3) * (k + 4)) - (k + 1) * (k + 2) * (k + 3)) := by ring

-- For a topologically trivial line bundle the terms with `ℓ` vanish, and the Chern numbers of the
-- tangent bundle remain.
example [ConnectedSpace X] {ι : Type*} (L : LineCocycle E X ι) (hL : L.IsContinuouslyTrivial) :
    24 * (moduleEulerChar (moduleTensor (tangentSheaf E X) L.moduleSheaf) : ℚ) =
      evenIntegralInCoordinates E X e (12 * tangentChernInCoordinates E X e 1 ^ 3 -
        19 * (tangentChernInCoordinates E X e 1 * tangentChernInCoordinates E X e 2) + 12 * tangentChernInCoordinates E X e 3) := by
  have d : Module.finrank ℂ E = 3 := e.toLinearEquiv.finrank_eq.trans (by simp)
  have h := threefold_riemannRoch_twistedTangent E X d L
  rw [evenIntegral_eq_inCoordinates E X e] at h
  simp only [tangentChern_eq_inCoordinates E X e] at h
  rw [h, lineChern_eq_zero E X L hL]
  refine congrArg (evenIntegralInCoordinates E X e) ?_
  ring

-- On the empty space the same sheaf has local frames of ranks zero and one.
example [IsEmpty X]
    (k : ℕ) :
    sheafChern E X N (r := 0) (fun x ↦ isEmptyElim x) k =
      sheafChern E X N (r := 1) (fun x ↦ isEmptyElim x) k :=
  sheafChern_eq_of_iso E X N (r := 0) (fun x ↦ isEmptyElim x)
    N (r' := 1) (fun x ↦ isEmptyElim x) ⟨CategoryTheory.Iso.refl N⟩ k

end Threefold

section ThreefoldWithoutFiniteDimensionalInput

open ComplexGeometry IndexInterop
open scoped ContDiff Manifold

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
variable (d : Module.finrank ℂ E = 3)
local notation "t" => tangentChern E X (hE := Module.finite_of_finrank_eq_succ d)

example : (structureEulerChar E X : ℚ) =
    1 / 24 * evenIntegral E X (hE := Module.finite_of_finrank_eq_succ d) (t 1 * t 2) :=
  structureEulerChar_threefold E X d

end ThreefoldWithoutFiniteDimensionalInput

/-! The top Chern number in cases with a separate answer. -/
section TopChernNumber

open IndexInterop ComplexGeometry ComplexGeometry.ANNSComparison Module TauCeti
open AtiyahSinger AtiyahSinger.ComplexBundle ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold TauCeti.ComplexManifold

-- Recover the original arbitrary-coordinate top Chern formula from the comparison maps.
private theorem topChernNumber_inCoordinates (E X : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X] {n : ℕ}
    (e : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e n) =
      (topologicalEulerChar X : ℚ) := by
  have hn : finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (by simp)
  subst n
  rw [← evenIntegral_eq_inCoordinates E X e, ← tangentChern_eq_inCoordinates E X e]
  exact topChernNumber_eq_eulerChar E X

-- The first Chern class of the tangent bundle of the Riemann sphere has integral two.
open scoped RiemannSphere in
example (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    evenIntegralInCoordinates ℂ RiemannSphere e (tangentChernInCoordinates ℂ RiemannSphere e 1) = 2 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) RiemannSphere
  rw [topChernNumber_inCoordinates ℂ RiemannSphere e, topologicalEulerChar_eq_eulerChar]
  have h : TauCeti.eulerChar RiemannSphere = 2 :=
    (eulerChar_onePoint (V := ℂ)).trans (by rw [Complex.finrank_real_complex]; norm_num)
  rw [h]
  norm_num

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

-- The second Chern class of a K3 surface has integral 24.
example [ConnectedSpace X] (h : IsK3Surface E X) (e : E ≃L[ℂ] (Fin 2 → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 2) = 24 := by
  rw [topChernNumber_inCoordinates E X e, h.eulerChar_eq_twentyFour]
  norm_num

-- A Chern number other than the top one does not depend on the coordinates.
example (e e' : E ≃L[ℂ] (Fin 3 → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 1 ^ 3) =
      evenIntegralInCoordinates E X e' (tangentChernInCoordinates E X e' 1 ^ 3) := by
  rw [evenIntegral_eq_of_coordinates E X e e', tangentChern_eq_of_coordinates E X e e']

-- A Chern number of a locally free sheaf does not depend on the coordinates.
example (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {r : ℕ}
    (hf : HolomorphicModule.HasLocalFrames N r) (e e' : E ≃L[ℂ] (Fin 3 → ℂ)) :
    evenIntegralInCoordinates E X e (sheafChernInCoordinates E X e N hf 1 * sheafChernInCoordinates E X e N hf 2) =
      evenIntegralInCoordinates E X e' (sheafChernInCoordinates E X e' N hf 1 * sheafChernInCoordinates E X e' N hf 2) := by
  rw [evenIntegral_eq_of_coordinates E X e e', sheafChern_eq_of_coordinates E X N hf e e' 1,
    sheafChern_eq_of_coordinates E X N hf e e' 2]

-- In dimension zero the integral counts the points, so several components are allowed.
example [DiscreteTopology X] [Finite X] (e : E ≃L[ℂ] (Fin 0 → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 0) = Nat.card X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  rw [topChernNumber_inCoordinates E X e, topologicalEulerChar_eq_eulerChar,
    eulerChar_of_discreteTopology]
  norm_num

-- On a surface the theorem behind the Noether formula concerns the same integral and class.
attribute [local instance] holTangentNorm holTangentNormedSpace in
example (e : E ≃L[ℂ] (Fin 2 → ℂ)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 2) = (TauCeti.eulerChar X : ℚ) := by
  refine Eq.trans ?_ (surface_euler_eq_second_chern E X e).symm
  unfold evenIntegralInCoordinates tangentChernInCoordinates evenChern
  simp only [LinearMap.comp_apply, singularEvenCohomologyComponent_of]
  rfl

end TopChernNumber

section TopologicalEulerInterface

open ComplexGeometry Module TauCeti
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

-- Noether's formula does not require connectedness.
example [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2) :
    topologicalEulerChar X = 12 * structureEulerChar E X - canonicalSquare X d :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (noether_formula X d))

example (h : IsK3Surface E X) : topologicalEulerChar X = 24 := h.eulerChar_eq_twentyFour
example (h : IsEnriquesSurface E X) : topologicalEulerChar X = 12 := h.eulerChar_eq_twelve
example (h : IsK3Surface E X) : bettiNumber X 2 = 22 := h.secondBetti_eq_twentyTwo
example (h : IsEnriquesSurface E X) : bettiNumber X 2 = 10 := h.secondBetti_eq_ten

-- The finite CW formulation follows by rewriting the characteristic.
example [T2Space X] [CompactSpace X] [FiniteCWType X]
    (d : finrank ℂ E = 2) :
    canonicalSquare X d + TauCeti.eulerChar X = 12 * structureEulerChar E X := by
  rw [← topologicalEulerChar_eq_eulerChar]
  exact noether_formula X d

end TopologicalEulerInterface

/-!
# Trust boundary of the compiled library

Record the dependencies of the entry points in human-readable form and check every
declaration in the compiled local modules, including private helpers and generated proofs.
The module list is matched against the source tree by `check.py`.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`ComplexGeometryHRR, `AtiyahSinger, `ComplexGeometry, `PaperLib, `TauCeti, `CompactSections, `ANNS,
    `SeveralComplexVariables, `ComplexAnalysis, `ToMathlib, `Oka]
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf mod) then
      for decl in data.constNames do
        let axioms ← collectAxioms decl
        for dep in axioms do
          unless permitted.contains dep do
            throwError "{decl} from {mod} depends on unexpected axiom {dep}"
      IO.println s!"checked-module {mod} {data.constNames.size}"

section TopologicalIntegralChern

open IndexInterop.ChernWeil AtiyahSinger AtiyahSinger.ComplexBundle Bundle
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (r : ℕ) (E : X → Type u) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]

example (h : @ContinuousHermitianMetric X _ E _ _
    (modelTopology (EuclideanSpace ℂ (Fin r)) E)) (k : ℕ) :
    integralChernClass r E k = chernClass r E h k :=
  integralChernClass_eq_chernClass r E h k

end TopologicalIntegralChern

section ChernWeil

open IndexInterop.ChernWeil AtiyahSinger AtiyahSinger.ComplexBundle Bundle ComplexGeometry
open scoped Manifold ContDiff TauCeti.ComplexManifold

attribute [local instance] vectorBundle_real_of_complex contMDiffVectorBundle_real_of_complex

/-- The comparison applies to the smooth complex bundles of the index theorem. -/
example {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℂ (Fin r)) E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hc : IsComplexLinearConnectionOn (n := n) (r := r) E cov)
    (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E; ContinuousHermitianMetric E)
    {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular (EuclideanSpace ℝ (Fin n)) M (2 * k) (Submodule.Quotient.mk
      (connectionChernForm cov (fun σ x hσ ↦ hc σ x hσ (Set.mem_univ x)) k)) =
        complexClass (chernClass r E h k) :=
  by
    rw [← integralChernClass_eq_chernClass r E h k]
    exact deRhamSingular_connectionChernForm cov _ hk

/-- The comparison requires no choice of a Hermitian metric. -/
example {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℂ (Fin r)) E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hc : IsComplexLinearConnectionOn (n := n) (r := r) E cov)
    {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular (EuclideanSpace ℝ (Fin n)) M (2 * k) (Submodule.Quotient.mk
      (connectionChernForm cov (fun σ x hσ ↦ hc σ x hσ (Set.mem_univ x)) k)) =
        complexClass (integralChernClass r E k) :=
  deRhamSingular_connectionChernForm cov _ hk

/-- A period formula for an arbitrary continuous Hermitian metric. -/
example {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℂ (Fin r)) E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hc : IsComplexLinearConnectionOn (n := n) (r := r) E cov)
    (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E; ContinuousHermitianMetric E)
    {k : ℕ} (hk : k ≠ 0) (z : (ComplexGeometry.Singular.chains M).cycles (2 * k)) :
    complexDeRhamPeriodEquiv (EuclideanSpace ℝ (Fin n)) M (2 * k)
      (Submodule.Quotient.mk
        (connectionChernForm cov (fun σ x hσ ↦ hc σ x hσ (Set.mem_univ x)) k))
      (cycleClass z) =
        (integralValue (chernClass r E h k)
          (cycleClass z) : ℂ) :=
  by
    rw [← integralChernClass_eq_chernClass r E h k]
    exact period_connectionChernForm cov _ hk z

/-- The period formula requires no choice of a Hermitian metric. -/
example {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] [T2Space M] [CompactSpace M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [IsSmoothComplexBundle (n := n) (r := r) E]
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℂ (Fin r)) E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hc : IsComplexLinearConnectionOn (n := n) (r := r) E cov)
    {k : ℕ} (hk : k ≠ 0) (z : (ComplexGeometry.Singular.chains M).cycles (2 * k)) :
    complexDeRhamPeriodEquiv (EuclideanSpace ℝ (Fin n)) M (2 * k)
      (Submodule.Quotient.mk
        (connectionChernForm cov (fun σ x hσ ↦ hc σ x hσ (Set.mem_univ x)) k))
      (cycleClass z) =
        (integralValue (integralChernClass r E k)
          (cycleClass z) : ℂ) :=
  period_connectionChernForm cov _ hk z

/-- The metric-dependent formula is recovered for an arbitrary finite-dimensional real model. -/
example {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
    [T2Space M] [CompactSpace M] {r : ℕ} (E : M → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E]
    [ContMDiffVectorBundle ∞ (EuclideanSpace ℂ (Fin r)) E 𝓘(ℝ, F)]
    (cov : CovariantDerivative 𝓘(ℝ, F) (EuclideanSpace ℂ (Fin r)) E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hc : IsComplexLinear cov)
    (h : @ContinuousHermitianMetric M _ E _ _
      (modelTopology (EuclideanSpace ℂ (Fin r)) E)) {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular F M (2 * k) (Submodule.Quotient.mk (connectionChernForm cov hc k)) =
      complexClass (chernClass r E h k) := by
  rw [← integralChernClass_eq_chernClass r E h k]
  exact deRhamSingular_connectionChernForm cov hc hk

/-- A holomorphic line bundle on a compact manifold has a connection whose first Chern form is the
curvature form of a metric divided by `2π`. -/
example {E M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M]
    (L : LineCocycle E M ι) : ∃ a : SurfaceAnalysis.Curvature.Weight L,
      (connectionChernForm (lineChernConnection a) (isComplexLinear_lineChernConnection a) 1).val =
        (2 * Real.pi : ℂ)⁻¹ • TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM a.form :=
  let ⟨a⟩ := SurfaceAnalysis.Curvature.weight_exists L
  ⟨a, connectionChernForm_lineChernConnection a⟩

open scoped RiemannSphere in
/-- On the Riemann sphere the curvature form of every metric on the hyperplane line has integral
`2π`. -/
example (a : SurfaceAnalysis.Curvature.Weight RiemannSphere.hyperplane) :
    deRhamPeriodEquiv ℂ RiemannSphere 2 (TauCeti.deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 ⟨a.form, a.closed⟩)
      (curveFundamentalClass RiemannSphere) = 2 * Real.pi := by
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (Singular.chains RiemannSphere) 2 (curveFundamentalClass RiemannSphere)
  have h := period_weight_form a z
  rw [show cycleClass z = curveFundamentalClass RiemannSphere from hz,
    LineCocycle.chernPeriods_curveFundamentalClass, RiemannSphere.degree_hyperplane] at h
  simpa using h

/-- On the Riemann sphere every integral class of degree two has type `(1, 1)`. -/
example (c : ANNS.AlgebraicTopology.SingularCohomology RiemannSphere ℤ 2) :
    integralDeRhamClass ℂ ((Singular.integralCohomologyEquiv RiemannSphere 2).symm c) ∈
      hodgePiece ℂ RiemannSphere 2 1 1 := by
  have h₀ : Subsingleton (moduleCohomology (HolomorphicForm.moduleSheaf ℂ RiemannSphere 0) 2) :=
    ComplexGeometry.ANNSComparison.subsingleton_holomorphicForm_cohomology ℂ RiemannSphere
      (Or.inr (by simp))
  have h : Subsingleton (holomorphicCohomology ℂ RiemannSphere 2) :=
    (moduleCohomologyEquiv (q := 2) (HolomorphicForm.zeroIso ℂ RiemannSphere)).toEquiv.subsingleton
  obtain ⟨L, hL⟩ := LineCocycle.surjective_firstChern ℂ RiemannSphere h c
  apply (exists_firstChern_iff_mem_hodgePiece ((Singular.integralCohomologyEquiv RiemannSphere 2).symm c)).mp
  refine ⟨L, ?_⟩
  apply (Singular.integralCohomologyEquiv RiemannSphere 2).injective
  simpa only [L.integralCohomologyEquiv_firstChernLift, LinearEquiv.apply_symm_apply] using hL

end ChernWeil

open ComplexGeometry in
open scoped RiemannSphere in
/-- The first Chern number of the hyperplane line on the sphere is one. -/
example : IndexInterop.evenIntegral ℂ RiemannSphere
    (IndexInterop.lineChern ℂ RiemannSphere RiemannSphere.hyperplane) = 1 := by
  rw [IndexInterop.evenIntegral_lineChern, RiemannSphere.degree_hyperplane]
  norm_num

#print axioms IndexInterop.absolute_transport
#print axioms IndexInterop.absolute_forget
#print axioms IndexInterop.framed_coefficient_eq_actual
#print axioms IndexInterop.euler_eq_actual_bundle_characteristic_number
#print axioms IndexInterop.coefficient_rank
#print axioms IndexInterop.coefficient_finite
#print axioms IndexInterop.coefficient_class
#print axioms IndexInterop.coefficient_class_frames
#print axioms IndexInterop.chart_inverse_smooth
#print axioms IndexInterop.cotangentInChart
#print axioms IndexInterop.chart_covector_jet
#print axioms IndexInterop.complexTransition
#print axioms IndexInterop.transition_derivative
#print axioms IndexInterop.cotangent_change
#print axioms IndexInterop.antiholomorphicPart_overlap
#print axioms IndexInterop.antiholomorphicPart
#print axioms IndexInterop.antiholomorphicPart_real
#print axioms IndexInterop.antiholomorphicPart_injective
#print axioms IndexInterop.antiholomorphicPart_smul
#print axioms IndexInterop.antiholomorphicPart_pull
#print axioms IndexInterop.antiholomorphicPart_normal
#print axioms IndexInterop.boundary_on_simplex
#print axioms IndexInterop.continuous_of_pullback_cover
#print axioms IndexInterop.isoOfPullbackCover
#print axioms IndexInterop.canonical_intersection_scaled
#print axioms IndexInterop.chart_multiplier
#print axioms IndexInterop.center_injective
#print axioms IndexInterop.centeredChart
#print axioms IndexInterop.centeredChart_zero
#print axioms IndexInterop.centeredChart_homology
#print axioms IndexInterop.existsUnique_chart_positivity
#print axioms IndexInterop.relative_comp_value
#print axioms IndexInterop.chart_source_value
#print axioms IndexInterop.line_character_first
#print axioms IndexInterop.cocycle_character_first
#print axioms IndexInterop.normOnFiber
#print axioms IndexInterop.scalarsOnFiber
#print axioms IndexInterop.indexChern
#print axioms IndexInterop.cocycle_euler
#print axioms IndexInterop.smul_opposite
#print axioms IndexInterop.cocycle_chern
#print axioms IndexInterop.cocycleFrameHom
#print axioms IndexInterop.cocycleFrameIso
#print axioms IndexInterop.cocycleKClass
#print axioms IndexInterop.cocycleKClass_zero
#print axioms IndexInterop.cocycleKClass_first
#print axioms IndexInterop.character_twist_first
#print axioms IndexInterop.cocycle_twist_character
#print axioms IndexInterop.coefficientIso
#print axioms IndexInterop.coefficient_class_of_sheafIso
#print axioms IndexInterop.coefficientColumns
#print axioms IndexInterop.coefficientColumns_pure
#print axioms IndexInterop.coefficientColumns_map
#print axioms IndexInterop.coefficientTensor_map
#print axioms IndexInterop.asOrientation
#print axioms IndexInterop.compact_projection
#print axioms IndexInterop.compact_projection_rat
#print axioms IndexInterop.support_pairing
#print axioms IndexInterop.integral_pairing
#print axioms IndexInterop.integral_int
#print axioms IndexInterop.Bar.finrank_bar
#print axioms IndexInterop.Bar.continuous_conjugate
#print axioms IndexInterop.Bar.finiteRank
#print axioms IndexInterop.Bar.line
#print axioms IndexInterop.Bar.map
#print axioms IndexInterop.conjugate_rationalChern_one
#print axioms IndexInterop.conjugate_rationalChern_two
#print axioms IndexInterop.constantTensorHom
#print axioms IndexInterop.constantTensorIso
#print axioms IndexInterop.columns
#print axioms IndexInterop.columns_apply
#print axioms IndexInterop.smooth_columns
#print axioms IndexInterop.coordinateFirst
#print axioms IndexInterop.coordinateFirst_apply
#print axioms IndexInterop.expression_from_columns
#print axioms IndexInterop.antiholomorphicPart_real_matrix
#print axioms IndexInterop.cotangent_in_center
#print axioms IndexInterop.cotangent_flat
#print axioms IndexInterop.flat_in_chart
#print axioms IndexInterop.display_metric_center
#print axioms IndexInterop.covector_coordinates_flat
#print axioms IndexInterop.coord_toComplex
#print axioms IndexInterop.smooth_interleavedChartMatrix
#print axioms IndexInterop.interleavedChartMatrix
#print axioms IndexInterop.cotangent_euler_eq_characteristic_number
#print axioms IndexInterop.cotangentSheafIso
#print axioms IndexInterop.dual_of_derivative
#print axioms IndexInterop.dual_linear_apply
#print axioms IndexInterop.normalizedDual
#print axioms IndexInterop.covectorCoordinates
#print axioms IndexInterop.covectorCoordinates_jet
#print axioms IndexInterop.covectorCoordinates_injective
#print axioms IndexInterop.covectorEquiv
#print axioms IndexInterop.normalizedDual_injective
#print axioms IndexInterop.covectorEquiv_inverse
#print axioms IndexInterop.reverse_cycle
#print axioms IndexInterop.normalize_pair
#print axioms IndexInterop.integral_line_degree
#print axioms IndexInterop.display_inverse_smooth
#print axioms IndexInterop.display_covector
#print axioms IndexInterop.display_covector_jet
#print axioms IndexInterop.dolbeault_symbol_equiv
#print axioms IndexInterop.dolbeault_elliptic
#print axioms IndexInterop.covector_display
#print axioms IndexInterop.dolbeault_symbol_scalar_evaluation
#print axioms IndexInterop.dolbeault_class
#print axioms IndexInterop.dolbeault_base_number
#print axioms IndexInterop.dolbeault_boundary
#print axioms IndexInterop.SectionModel.externalBundle
#print axioms IndexInterop.SectionModel.sameSections
#print axioms IndexInterop.SectionModel.toExternalSections
#print axioms ComplexGeometry.DolCoordinates.euclideanSectionOperator_index
#print axioms IndexInterop.transported
#print axioms IndexInterop.kills
#print axioms IndexInterop.differential
#print axioms IndexInterop.change_submodules
#print axioms IndexInterop.differential_index
#print axioms IndexInterop.model_index
#print axioms IndexInterop.dual_rationalChern_one
#print axioms IndexInterop.dual_rationalChern_two
#print axioms IndexInterop.no_increment
#print axioms IndexInterop.slit_increment
#print axioms IndexInterop.characterAfterIntegration
#print axioms IndexInterop.even_base_convolution
#print axioms IndexInterop.ordinaryDegree
#print axioms IndexInterop.integratedWeight
#print axioms IndexInterop.top_degree_convolution
#print axioms IndexInterop.exteriorPart
#print axioms IndexInterop.exteriorColumns
#print axioms IndexInterop.exteriorColumns_apply
#print axioms IndexInterop.exteriorColumns_clifford
#print axioms IndexInterop.read_exteriorColumns
#print axioms IndexInterop.positive_fiber_transport
#print axioms IndexInterop.complex_fiber_positive
#print axioms IndexInterop.continuous_linear_tmul
#print axioms IndexInterop.RealSpace
#print axioms IndexInterop.Model
#print axioms IndexInterop.scalars
#print axioms IndexInterop.unitFunction
#print axioms IndexInterop.action
#print axioms IndexInterop.unit_action
#print axioms IndexInterop.evalCoord
#print axioms IndexInterop.KillsZeroJet
#print axioms IndexInterop.scalar_cut
#print axioms IndexInterop.frame_cut
#print axioms IndexInterop.map_germ
#print axioms IndexInterop.local_data
#print axioms IndexInterop.section_smooth
#print axioms IndexInterop.section_smoothOn
#print axioms IndexInterop.derivative_component
#print axioms IndexInterop.action_rule
#print axioms IndexInterop.expression_at
#print axioms IndexInterop.differential_of_jet
#print axioms IndexInterop.Bar.reverse_iff
#print axioms IndexInterop.Bar.inverse_series
#print axioms IndexInterop.Bar.todd_series
#print axioms IndexInterop.Bar.todd_iso_sum
#print axioms IndexInterop.flatPunctured
#print axioms IndexInterop.boundary_along_flat
#print axioms IndexInterop.subspace
#print axioms IndexInterop.relativeIso
#print axioms IndexInterop.projection
#print axioms IndexInterop.relativeHomologyIso
#print axioms IndexInterop.homologyProjection
#print axioms IndexInterop.localIso
#print axioms IndexInterop.asGenerator
#print axioms IndexInterop.asGenerator_one
#print axioms IndexInterop.global_projects
#print axioms IndexInterop.global_character_two
#print axioms IndexInterop.global_character_first
#print axioms IndexInterop.tangentMatrixCore
#print axioms IndexInterop.positive_real_transition
#print axioms IndexInterop.unique_interleaved_orientation
#print axioms IndexInterop.interleavedOrientation
#print axioms IndexInterop.interleaved_orientation_chart
#print axioms IndexInterop.signed_cup
#print axioms IndexInterop.index_pair
#print axioms IndexInterop.index_intersection
#print axioms IndexInterop.integerAbs
#print axioms IndexInterop.integer_forget
#print axioms IndexInterop.integer_abs_natural
#print axioms IndexInterop.IntegerLinearity
#print axioms IndexInterop.coefficientLinearity
#print axioms IndexInterop.linearity_eq
#print axioms IndexInterop.integerIso
#print axioms IndexInterop.integer_natural
#print axioms IndexInterop.tangentThom
#print axioms IndexInterop.integrated_tangent_thom
#print axioms IndexInterop.paired_basis
#print axioms IndexInterop.tangent_paired_basis
#print axioms IndexInterop.interleavedInner
#print axioms IndexInterop.interleaved_inner_chart
#print axioms IndexInterop.smooth_interleavedInner
#print axioms IndexInterop.interleavedMetric
#print axioms IndexInterop.polynomialClass
#print axioms IndexInterop.index_of_polynomial
#print axioms IndexInterop.kronecker_agrees
#print axioms IndexInterop.toPair
#print axioms IndexInterop.toPair_inclusion
#print axioms IndexInterop.relative_evaluation
#print axioms IndexInterop.relative_cap
#print axioms IndexInterop.pairing
#print axioms IndexInterop.pairing_kronecker
#print axioms IndexInterop.pairing_relative
#print axioms IndexInterop.toPair_rational
#print axioms IndexInterop.pairing_rational
#print axioms IndexInterop.zeroMap
#print axioms IndexInterop.line_return
#print axioms IndexInterop.line_chern
#print axioms IndexInterop.index_chern_euler
#print axioms IndexInterop.index_chern_lift
#print axioms IndexInterop.line_example
#print axioms IndexInterop.surfaceIntegral
#print axioms IndexInterop.surface_integral_eq
#print axioms IndexInterop.plane_example
#print axioms IndexInterop.blowup_example
#print axioms IndexInterop.toCoordinates
#print axioms IndexInterop.unitTopology
#print axioms IndexInterop.toModel
#print axioms IndexInterop.line_finite
#print axioms IndexInterop.line_rank
#print axioms IndexInterop.map_integer
#print axioms IndexInterop.line_normalization
#print axioms IndexInterop.plane_thom_normalized
#print axioms IndexInterop.line_restriction_pair
#print axioms IndexInterop.toThom
#print axioms IndexInterop.lineRelative
#print axioms IndexInterop.frame_ne
#print axioms IndexInterop.fromPlane
#print axioms IndexInterop.frame_square
#print axioms IndexInterop.plane_square
#print axioms IndexInterop.line_restriction
#print axioms IndexInterop.Bar.first_chern
#print axioms IndexInterop.Bar.negative_root
#print axioms IndexInterop.Bar.inverse_line
#print axioms IndexInterop.Bar.series_line
#print axioms IndexInterop.plane_evaluation
#print axioms IndexInterop.line_sign_value
#print axioms IndexInterop.plane_generator_value
#print axioms IndexInterop.metric_boundary_square
#print axioms IndexInterop.displayBundleIso_eq_point
#print axioms IndexInterop.displayPointIso_overlap
#print axioms IndexInterop.center_normal_clifford
#print axioms IndexInterop.center_exteriorParity
#print axioms IndexInterop.tangent_center_equiv
#print axioms IndexInterop.exterior_contract_natural
#print axioms IndexInterop.exterior_clifford_natural
#print axioms IndexInterop.exterior_cliffordParity_natural
#print axioms IndexInterop.displayCoefficientHom
#print axioms IndexInterop.displayCoefficientIso
#print axioms IndexInterop.conjugateMetricBundleHom
#print axioms IndexInterop.conjugateMetricBundleIso
#print axioms IndexInterop.conjugateMetricFiberEquiv
#print axioms IndexInterop.conjugateMetricFiberEquiv_apply
#print axioms IndexInterop.dual_coefficient_eq_conjugate
#print axioms IndexInterop.constantDisplayLinear
#print axioms IndexInterop.metricCotangentHomeomorph_base
#print axioms IndexInterop.metricCotangentHomeomorph_control
#print axioms IndexInterop.metricCotangentHomeomorph
#print axioms IndexInterop.metricCotangentHomeomorph_apply_real
#print axioms IndexInterop.metricCotangentHomeomorph_apply
#print axioms IndexInterop.metricCotangentPullbackIsoDirect
#print axioms IndexInterop.metricCotangentPullbackIso_apply
#print axioms IndexInterop.metricCotangentTwistedIso
#print axioms IndexInterop.metricCotangentTwistedIso_apply
#print axioms IndexInterop.displayBundleIso_pure
#print axioms IndexInterop.displayBundleIso
#print axioms IndexInterop.displayPointIso_pure
#print axioms IndexInterop.displayPointIso
#print axioms IndexInterop.displayDolbeaultHom
#print axioms IndexInterop.displayDolbeaultIso
#print axioms IndexInterop.displayDolbeault_coordinate_change
#print axioms IndexInterop.metric_dual_coordinate
#print axioms IndexInterop.continuous_metric_dual_on_frame
#print axioms IndexInterop.metricColumns_pull
#print axioms IndexInterop.fixedDisplay_metricColumns_pull
#print axioms IndexInterop.display_metric_exterior_family
#print axioms IndexInterop.display_exterior_family_inverse
#print axioms IndexInterop.cotangent_anti_row
#print axioms IndexInterop.metricLetter_pull
#print axioms IndexInterop.metricExterior_pull
#print axioms IndexInterop.metricDual_pull
#print axioms IndexInterop.exteriorMap_evenOdd
#print axioms IndexInterop.metricExterior_factor
#print axioms IndexInterop.metricColumns_parity
#print axioms IndexInterop.metricExterior_factor_comp
#print axioms IndexInterop.continuous_frame_pairing
#print axioms IndexInterop.continuous_frame_vector
#print axioms IndexInterop.global_even_normal_read
#print axioms IndexInterop.global_odd_normal_read
#print axioms IndexInterop.metricGlobalIso
#print axioms IndexInterop.metricGlobalIso_normal_pure
#print axioms IndexInterop.dolbeault_characteristic_number
#print axioms IndexInterop.supported_homeomorph_equiv_symm
#print axioms IndexInterop.display_metricDual_bijective
#print axioms IndexInterop.display_metric_continuous
#print axioms IndexInterop.display_metricDual_continuous
#print axioms IndexInterop.displayMetricHom
#print axioms IndexInterop.displayMetricIso
#print axioms IndexInterop.tangentMetricIso_apply
#print axioms IndexInterop.coefficientIso_apply
#print axioms IndexInterop.metricExterior_normal
#print axioms IndexInterop.metricColumns_normal
#print axioms IndexInterop.normalExterior_clifford
#print axioms IndexInterop.metricColumns_normal_inverse
#print axioms IndexInterop.normal_isometry
#print axioms IndexInterop.metricExterior_one
#print axioms IndexInterop.metricPointColumns_normal
#print axioms IndexInterop.fixedDisplay_frame_read
#print axioms IndexInterop.fixedDisplay_coefficient_read
#print axioms IndexInterop.tangent_chart_coordinate
#print axioms IndexInterop.exteriorParityLinearEquiv
#print axioms IndexInterop.metricDualEuclideanEquiv
#print axioms IndexInterop.metricPointColumns
#print axioms IndexInterop.metricPointColumns_pure
#print axioms IndexInterop.displayPointIso_overlap_pure
#print axioms IndexInterop.metric_pulled_boundary_apply
#print axioms IndexInterop.fixedDisplay_metricColumns_overlap
#print axioms IndexInterop.localTriv_center
#print axioms IndexInterop.dolbeault_class_metric_thom
#print axioms IndexInterop.dolbeault_class_tangent_thom
#print axioms IndexInterop.display_tangent_coordinates_continuous
#print axioms IndexInterop.displayTangentMetricHom
#print axioms IndexInterop.displayTangentMetricIso
#print axioms IndexInterop.fixedDisplay_tangent_change
#print axioms IndexInterop.supported_homeomorph_trans
#print axioms IndexInterop.supported_transport_triangle
#print axioms ComplexGeometry.noether_formula
#print axioms IndexInterop.exterior_action
#print axioms IndexInterop.dolbeault_exterior_action
#print axioms ComplexGeometry.chernCharacterToddNumber
#print axioms ComplexGeometry.chernCharacterToddNumber_eq_in_coordinates
#print axioms ComplexGeometry.hirzebruchRiemannRoch
#print axioms ComplexGeometry.chernCharacterToddNumber_eq_of_iso
#print axioms ComplexGeometry.hirzebruchRiemannRoch_sum
#print axioms ComplexGeometry.chernCharacterToddNumber_rank_zero
#print axioms ComplexGeometry.chernCharacterToddNumber_dimension_zero
#print axioms ComplexGeometry.chernCharacterToddNumber_add_of_shortExact
#print axioms IndexInterop.CupComparison.front_face_eq
#print axioms IndexInterop.CupComparison.back_face_eq
#print axioms IndexInterop.CupComparison.tensor_unit_apply
#print axioms IndexInterop.CupComparison.cochain_cup_eq
#print axioms IndexInterop.CupComparison.cocycle_class_eq
#print axioms IndexInterop.CupComparison.cocycle_value_eq
#print axioms IndexInterop.CupComparison.cohomology_cup_eq
#print axioms IndexInterop.CupComparison.surface_cup_intersection
#print axioms IndexInterop.pairing_support
#print axioms IndexInterop.pairing_fundamental
#print axioms IndexInterop.planeOrientation
#print axioms IndexInterop.LiftPlane
#print axioms IndexInterop.downPlane
#print axioms IndexInterop.dim_lift
#print axioms IndexInterop.liftedOrientation
#print axioms IndexInterop.planeGenerator
#print axioms IndexInterop.generator_transport
#print axioms IndexInterop.plane_generator_spans
#print axioms IndexInterop.lineSign
#print axioms IndexInterop.line_generator
#print axioms IndexInterop.line_sign_unit
#print axioms IndexInterop.line_sign_sq
#print axioms IndexInterop.down_orientation
#print axioms IndexInterop.underlyingPlane
#print axioms IndexInterop.planeThom
#print axioms IndexInterop.lineFrame
#print axioms IndexInterop.realFrame
#print axioms IndexInterop.realFrame_eq
#print axioms IndexInterop.realFrame_inv
#print axioms IndexInterop.plane_thom_fiber
#print axioms IndexInterop.triangle_opposite
#print axioms IndexInterop.basePair
#print axioms IndexInterop.modelCycle
#print axioms IndexInterop.planeCycle
#print axioms IndexInterop.on_model
#print axioms IndexInterop.nonzero
#print axioms IndexInterop.period_on_model
#print axioms IndexInterop.plane_winding
#print axioms IndexInterop.presentationFrameHom
#print axioms IndexInterop.presentationFrameIso
#print axioms IndexInterop.twist_line_eq_neg_first
#print axioms IndexInterop.rank_two_twist_difference
#print axioms IndexInterop.evenCoordinates
#print axioms IndexInterop.oddCoordinates
#print axioms IndexInterop.read_clifford
#print axioms IndexInterop.dolbeault_boundary_clifford
#print axioms IndexInterop.tangent_integral_eq
#print axioms IndexInterop.real_complex_integral
#print axioms IndexInterop.real_velocity_interleaved
#print axioms IndexInterop.real_to_holomorphic_coordinates
#print axioms IndexInterop.continuous_realToHolomorphic
#print axioms IndexInterop.subsetMap
#print axioms IndexInterop.relative_natural
#print axioms IndexInterop.dualH
#print axioms IndexInterop.relativeCohomologyIso
#print axioms IndexInterop.forget_relative
#print axioms IndexInterop.pull_relative
#print axioms IndexInterop.relative_duality
#print axioms IndexInterop.integral_duality
#print axioms IndexInterop.right_thom_class
#print axioms IndexInterop.right_thom_boundary
#print axioms IndexInterop.right_thom_unique
#print axioms IndexInterop.class_of_twisted_square
#print axioms IndexInterop.coordinate_expansion
#print axioms IndexInterop.scalar_rule
#print axioms IndexInterop.coordinate_apply_one
#print axioms IndexInterop.exists_scalar_jet
#print axioms IndexInterop.coordinate_scalar_evaluation
#print axioms IndexInterop.symbol_applied
#print axioms IndexInterop.principal_symbol_scalar_evaluation
#print axioms IndexInterop.compact_class_scale
#print axioms IndexInterop.rational_compact_class_scale
#print axioms IndexInterop.support_integral_scale
#print axioms IndexInterop.manifold_integral_scale
#print axioms IndexInterop.sheafCharacteristicNumber
#print axioms IndexInterop.euler_eq_sheafCharacteristicNumber
#print axioms IndexInterop.sheafCharacteristicNumber_independent
#print axioms IndexInterop.operator_sheaf_index
#print axioms IndexInterop.continuous_fiber_sum
#print axioms IndexInterop.split_bundle
#print axioms IndexInterop.splitComplex_tmul
#print axioms IndexInterop.splitComplex_reIm
#print axioms IndexInterop.splitComplex_apply
#print axioms IndexInterop.splitComplex_bijective
#print axioms IndexInterop.Bar.series_iso
#print axioms IndexInterop.Bar.series_sum
#print axioms IndexInterop.Bar.finite_product
#print axioms IndexInterop.Bar.finite_conjugate
#print axioms IndexInterop.Bar.series_split
#print axioms IndexInterop.structure_euler_eq_todd
#print axioms IndexInterop.surfaceMultiplier_eq_one
#print axioms IndexInterop.planeReal_coord
#print axioms IndexInterop.centeredChart_core
#print axioms IndexInterop.interleaved_local_surface
#print axioms IndexInterop.cupSeries_two
#print axioms IndexInterop.determinantRotation
#print axioms IndexInterop.determinantFiberEquiv
#print axioms IndexInterop.determinantFiberEquiv_tmul
#print axioms IndexInterop.determinant_read_change
#print axioms IndexInterop.surfaceDetGlobalIso
#print axioms IndexInterop.surface_cotangent_kclass
#print axioms IndexInterop.surfaceDetLocalIso_eq
#print axioms IndexInterop.surfaceDetLocalIso
#print axioms IndexInterop.determinant_pairing_change
#print axioms IndexInterop.dual_weight_two_ring
#print axioms IndexInterop.dual_character_zero
#print axioms IndexInterop.dual_character_one
#print axioms IndexInterop.dual_character_two
#print axioms IndexInterop.dual_weight_two_cohomology
#print axioms IndexInterop.dual_characteristic_weight_two
#print axioms IndexInterop.surface_euler_eq_second_chern
#print axioms IndexInterop.even_intersection
#print axioms IndexInterop.even_canonical_square
#print axioms IndexInterop.evenCup_unit_left
#print axioms IndexInterop.evenCup_unit_right
#print axioms IndexInterop.surface_euler_difference
#print axioms IndexInterop.interleaved_surface_scale
#print axioms IndexInterop.interleaved_intersection
#print axioms IndexInterop.interleaved_canonical_square
#print axioms IndexInterop.integral_intersection
#print axioms IndexInterop.local_natural
#print axioms IndexInterop.local_open
#print axioms IndexInterop.modelPair
#print axioms IndexInterop.planeReal
#print axioms IndexInterop.planeCenter
#print axioms IndexInterop.planeCenter_punctured
#print axioms IndexInterop.planeIndexOrigin
#print axioms IndexInterop.recenter_euclidean
#print axioms IndexInterop.planeCoreOrigin
#print axioms IndexInterop.surfaceMultiplier
#print axioms IndexInterop.surfaceMultiplier_eq
#print axioms IndexInterop.surface_generator_eq
#print axioms IndexInterop.surface_interleaved_integral_eq
#print axioms IndexInterop.surface_cup_eq_intersection
#print axioms IndexInterop.twelve_structure_euler_eq_chern
#print axioms ComplexGeometry.surface_structure_euler
#print axioms IndexInterop.todd_coeff_two
#print axioms IndexInterop.todd_polynomial_two
#print axioms IndexInterop.twelve_smul_todd_two
#print axioms IndexInterop.character_one_series
#print axioms IndexInterop.thom_product_unit
#print axioms IndexInterop.thom_rank_two_characteristic_class
#print axioms ComplexGeometry.eulerChar_of_torsion_of_firstBetti_zero
#print axioms ComplexGeometry.IsK3Surface.eulerChar_eq_twentyFour
#print axioms ComplexGeometry.IsEnriquesSurface.eulerChar_eq_twelve
#print axioms ComplexGeometry.IsK3Surface.secondBetti_eq_twentyTwo
#print axioms ComplexGeometry.IsEnriquesSurface.secondBetti_eq_ten
#print axioms IndexInterop.commutator_boundary
#print axioms IndexInterop.commutator_boundary_apply
#print axioms IndexInterop.commutator_boundary_class
#print axioms IndexInterop.affine_positive_cycle
#print axioms IndexInterop.positive_tangent_class
#print axioms IndexInterop.tangentHermitian
#print axioms IndexInterop.tangent_complex_integral
#print axioms IndexInterop.tangent_character_pullback
#print axioms IndexInterop.holTangent_rank
#print axioms IndexInterop.holTangent_split
#print axioms IndexInterop.signed_base_tangent_thom
#print axioms IndexInterop.topological_index_tangent_thom
#print axioms IndexInterop.tangent_todd
#print axioms IndexInterop.tangent_thom_product
#print axioms IndexInterop.continuous_holomorphicToReal
#print axioms IndexInterop.realHolomorphicTotal
#print axioms IndexInterop.realHolomorphicTotal_apply
#print axioms IndexInterop.tangent_twist_intersection
#print axioms IndexInterop.tangent_twist_square
#print axioms IndexInterop.character_thom_series
#print axioms IndexInterop.thom_character_todd_cancel
#print axioms IndexInterop.thom_product_components
#print axioms IndexInterop.todd_polynomial_one
#print axioms IndexInterop.two_smul_todd_one
#print axioms IndexInterop.series_ext
#print axioms IndexInterop.coeff_series_mul
#print axioms IndexInterop.series_cup
#print axioms IndexInterop.series_sign_constant
#print axioms IndexInterop.series_sign
#print axioms IndexInterop.triangular_sign_cancel
#print axioms IndexInterop.todd_series_mul_inverse
#print axioms ComplexGeometry.surface_numbers_of_torsion_of_firstBetti_zero
#print axioms IndexInterop.lift_simplex
#print axioms IndexInterop.planePair
#print axioms IndexInterop.triangleClass
#print axioms IndexInterop.planePoint
#print axioms IndexInterop.triEdge
#print axioms IndexInterop.triEdge_apply
#print axioms IndexInterop.triEdge_continuous
#print axioms IndexInterop.triEdge_zero
#print axioms IndexInterop.triEdge_one
#print axioms IndexInterop.triEdge_two
#print axioms IndexInterop.tri_turns
#print axioms IndexInterop.deletedPlane
#print axioms IndexInterop.toComplex
#print axioms IndexInterop.toComplex_ne
#print axioms IndexInterop.boundaryTurn
#print axioms IndexInterop.triangle_winding
#print axioms IndexInterop.trivialLineBaseIso
#print axioms IndexInterop.trivialLineProductIso
#print axioms IndexInterop.product_line_coefficient_one
#print axioms IndexInterop.twisted_boundary
#print axioms IndexInterop.unit_character_cup_todd
#print axioms IndexInterop.todd_polynomial_three
#print axioms IndexInterop.twentyFour_mul_todd_three
#print axioms IndexInterop.structureEulerChar_eq_evenIntegral
#print axioms IndexInterop.threefold_riemannRoch_structure
#print axioms IndexInterop.psum_three
#print axioms IndexInterop.two_mul_evenCharacter_two
#print axioms IndexInterop.six_mul_evenCharacter_three
#print axioms IndexInterop.evenChern_eq_zero
#print axioms IndexInterop.euler_eq_evenIntegral
#print axioms IndexInterop.threefold_riemannRoch
#print axioms IndexInterop.threefold_riemannRoch_rankOne
#print axioms IndexInterop.bundleChern_eq
#print axioms IndexInterop.bundleChern_eq_of_sheafIso
#print axioms IndexInterop.sheafChern_eq_bundleChern
#print axioms IndexInterop.lineFiberMap_eq
#print axioms IndexInterop.bundleChern_one_eq_indexChern
#print axioms IndexInterop.lineChern_eq_firstChernLift
#print axioms IndexInterop.structureEulerChar_threefold
#print axioms IndexInterop.isSection_tensor
#print axioms IndexInterop.coefficient_class_tensor
#print axioms IndexInterop.classCharacter_mul
#print axioms IndexInterop.tangentSheafIso
#print axioms IndexInterop.twistedTangentIso
#print axioms IndexInterop.lineChern_eq_zero
#print axioms IndexInterop.complexCohomologyEulerClass_pullback
#print axioms IndexInterop.complexCohomologyEulerClass_eq_pullback_of_iso
#print axioms IndexInterop.evenChern_top
#print axioms IndexInterop.orientationSign_sq
#print axioms IndexInterop.realOrientationCycle_eq_sign
#print axioms IndexInterop.realOrientationClass_eq_sign
#print axioms IndexInterop.chart_orientationSign
#print axioms IndexInterop.rationalization_complexEulerClass
#print axioms IndexInterop.integral_eq_orientationSign
#print axioms IndexInterop.evenIntegral_eq_pairing_of_model
#print axioms IndexInterop.evenIntegral_eq_of_coordinates
#print axioms IndexInterop.tangentChern_eq_of_coordinates
#print axioms IndexInterop.topChernNumber_zero
#print axioms IndexInterop.topChernNumber_eq_eulerChar
#print axioms IndexInterop.topChernNumber_eq_sum_bettiNumber
#print axioms IndexInterop.orientationSign_curve
#print axioms IndexInterop.orientationSign_surface
#print axioms IndexInterop.evenIntegral
#print axioms IndexInterop.evenIntegralInCoordinates
#print axioms IndexInterop.tangentChern
#print axioms IndexInterop.tangentChernInCoordinates
#print axioms IndexInterop.sheafChern
#print axioms IndexInterop.sheafChernInCoordinates
#print axioms IndexInterop.evenIntegral_eq_inCoordinates
#print axioms IndexInterop.tangentChern_eq_inCoordinates
#print axioms IndexInterop.sheafChern_eq_inCoordinates
#print axioms IndexInterop.sheafChern_eq_of_iso
#print axioms IndexInterop.tangentChern_zero
#print axioms IndexInterop.sheafChern_one_line
#print axioms IndexInterop.sheafChern_tangent
#print axioms IndexInterop.hasLocalFrames_twistedTangent
#print axioms ComplexGeometry.hasLocalFrames_tangentSheaf
#print axioms IndexInterop.threefold_riemannRoch_sheaf
#print axioms IndexInterop.threefold_riemannRoch_line
#print axioms IndexInterop.threefold_riemannRoch_twistedTangent
#print axioms IndexInterop.sheafChern_eq_of_coordinates
#print axioms IndexInterop.ChernWeil.firstTraceClass_eq
#print axioms IndexInterop.ChernWeil.universal_firstTraceClass
#print axioms IndexInterop.ChernWeil.newton_chern_powerClass
#print axioms IndexInterop.ChernWeil.exists_smoothSummand
#print axioms IndexInterop.ChernWeil.isParallel_ambientConnection
#print axioms IndexInterop.ChernWeil.pullback_trace_ambientConnection
#print axioms IndexInterop.ChernWeil.existsUnique_isPowerForm
#print axioms IndexInterop.ChernWeil.connectionChernForm_one
#print axioms IndexInterop.ChernWeil.integralChernClass
#print axioms IndexInterop.ChernWeil.integralChernClass_eq_chernClass
#print axioms IndexInterop.ChernWeil.deRhamSingular_connectionChernForm
#print axioms IndexInterop.ChernWeil.period_connectionChernForm
#print axioms IndexInterop.ChernWeil.succ_mul_detCoeff
#print axioms IndexInterop.ChernWeil.det_curvature_eq_connectionChernForm
#print axioms IndexInterop.ChernWeil.lineChernConnection
#print axioms IndexInterop.ChernWeil.curvature_lineChernConnection
#print axioms IndexInterop.ChernWeil.connectionChernForm_lineChernConnection
#print axioms IndexInterop.ChernWeil.deRhamSingular_connectionChernForm_line
#print axioms IndexInterop.ChernWeil.period_weight_form
#print axioms IndexInterop.ChernWeil.integralDeRhamClass_firstChern_mem_hodgePiece
#print axioms IndexInterop.ChernWeil.exists_firstChern_iff_mem_hodgePiece

#print axioms IndexInterop.ChernWeil.deRhamClass_complexCurvatureForm
#print axioms IndexInterop.evenIntegral_lineChern
#print axioms IndexInterop.lineChern
