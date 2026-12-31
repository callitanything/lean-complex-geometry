module

public import ComplexGeometryHRR.ActualBundleHRR
public import ComplexGeometryHRR.BundleChern
public import ComplexGeometryHRR.ChernNumber
public import ComplexGeometryHRR.ToddFirstClass
public import ComplexGeometryHRR.ToddSeries

@[expose] public section

/-!
# Riemann–Roch on complex threefolds

The Euler characteristic of a locally free sheaf on a compact complex threefold, in terms of
the Chern classes of the bundle and of the holomorphic tangent bundle. For a bundle `V` of rank
`s`, with `c_i = c_i(V)` and `t_i = c_i(T_X)`, the formula is

`24 χ = ∫ 4(c₁³ - 3c₁c₂ + 3c₃) + 6t₁(c₁² - 2c₂) + 2(t₁² + t₂)c₁ + s t₁t₂`.

The classes are computed in coordinates `e` of the model space. The formula shows that the
total does not depend on `e`. Independence of each class and of each Chern number is
not proved here.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Bundle
attribute [local instance] holTangentNorm holTangentNormedSpace
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal t2Space_totalSpace locallyCompactSpace_totalSpace

/-- The combination of the components of weight at most three. -/
theorem threefold_identity {Y : Type} [TopologicalSpace Y]
    {s c₁ c₂ c₃ t₁ t₂ h₂ h₃ d₁ d₂ d₃ : SingularEvenCohomology ℚ Y}
    (e₂ : 2 * h₂ = c₁ ^ 2 - 2 * c₂) (e₃ : 6 * h₃ = c₁ ^ 3 - 3 * c₁ * c₂ + 3 * c₃)
    (f₁ : 2 * d₁ = t₁) (f₂ : 12 * d₂ = t₁ ^ 2 + t₂) (f₃ : 24 * d₃ = t₁ * t₂) :
    24 * (s * d₃ + c₁ * d₂ + h₂ * d₁ + h₃) =
      4 * (c₁ ^ 3 - 3 * c₁ * c₂ + 3 * c₃) + 6 * t₁ * (c₁ ^ 2 - 2 * c₂) +
        2 * (t₁ ^ 2 + t₂) * c₁ + s * (t₁ * t₂) := by
  linear_combination 4 * e₃ + s * f₃ + 2 * c₁ * f₂ + 12 * h₂ * f₁ + 6 * t₁ * e₂

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)
variable {s : ℕ} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H s) V)]
  (P : HolBundle.Presentation (coordinateAtlas E X e) V s)
  (hP : changeBase E X e N ≅ P.sheaf)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

/-- The Todd classes of weight zero, one and two of the tangent bundle, with denominators
cleared. -/
theorem tangentTodd_low :
    tangentTodd E X e 0 = 1 ∧ 2 * tangentTodd E X e 1 = tangentChern E X e 1 ∧
      12 * tangentTodd E X e 2 = tangentChern E X e 1 ^ 2 + tangentChern E X e 2 := by
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let g := tangentHermitian b (Tangent.Hermitian.choose b)
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (singularEvenCohomologyOf ℚ X 0) (toddClassComponent_zero HT g)).trans ?_
    exact singularEvenCohomologyOf_one ℚ X
  · have h := congrArg (singularEvenCohomologyOf ℚ X 1) (two_smul_todd_one HT g)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at h
    exact h
  · have h := congrArg (singularEvenCohomologyOf ℚ X 2) (twelve_smul_todd_two HT g)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, map_add] at h
    refine h.trans (congrArg (· + tangentChern E X e 2) ?_)
    refine (singularEvenCohomologyOf_cup ℚ X 1 1 _ _).trans (pow_two _).symm

/-- The classes of the tangent bundle in the formulas are those of the holomorphic bundle. -/
theorem bundleChern_tangent (k : ℕ) :
    bundleChern (Tangent.bundle (pure E X e)).data k = tangentChern E X e k := by
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  exact bundleChern_eq (Tangent.bundle b).data (tangentHermitian b (Tangent.Hermitian.choose b)) k

include hf hP in
/-- Hirzebruch–Riemann–Roch with the products written in the ring of even cohomology. -/
theorem euler_eq_evenIntegral :
    (moduleEulerChar N : ℚ) = evenIntegral E X e
      (∑ i ∈ Finset.antidiagonal n,
        classCharacter (coefficient_class P) i.1 * tangentTodd E X e i.2) := by
  refine (euler_eq_actual_bundle_characteristic_number E X e N hf P hP).trans ?_
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let u (j : ℕ) := chernCharacterKZeroComponent X j (coefficient_class P)
  let t := toddClassComponent HT (tangentHermitian b (Tangent.Hermitian.choose b))
  have h : ∑ i ∈ Finset.antidiagonal n,
      classCharacter (coefficient_class P) i.1 * tangentTodd E X e i.2 =
        singularEvenCohomologyOf ℚ X n (cupSeries u t n) :=
    (singularEvenCohomologyOf_cupSeries u t n).symm
  rw [h]
  unfold evenIntegral
  simp only [LinearMap.comp_apply, singularEvenCohomologyComponent_of]
  rfl

omit hP in
include hf in
/-- **Riemann–Roch on threefolds.** The Euler characteristic of the sheaf of sections of a
holomorphic bundle `V`, with the denominator cleared. The rank of `V` is `s`. The number `r` is
the rank of the local frames of the sheaf. -/
theorem threefold_riemannRoch (e : E ≃L[ℂ] (Fin 3 → ℂ))
    (P : HolBundle.Presentation (coordinateAtlas E X e) V s)
    (hP : changeBase E X e N ≅ P.sheaf) :
    24 * (moduleEulerChar N : ℚ) = evenIntegral E X e
      (4 * (bundleChern P 1 ^ 3 - 3 * bundleChern P 1 * bundleChern P 2 + 3 * bundleChern P 3) +
        6 * tangentChern E X e 1 * (bundleChern P 1 ^ 2 - 2 * bundleChern P 2) +
        2 * (tangentChern E X e 1 ^ 2 + tangentChern E X e 2) * bundleChern P 1 +
        s * (tangentChern E X e 1 * tangentChern E X e 2)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := classCharacter_bundle P
  obtain ⟨t₀, t₁, t₂⟩ := tangentTodd_low E X e
  have t₃ := twentyFour_mul_tangentTodd_three E X e
  have hs : 24 * (∑ i ∈ Finset.antidiagonal 3,
      classCharacter (coefficient_class P) i.1 * tangentTodd E X e i.2) =
      24 * (s * tangentTodd E X e 3 + bundleChern P 1 * tangentTodd E X e 2 +
        classCharacter (coefficient_class P) 2 * tangentTodd E X e 1 +
          classCharacter (coefficient_class P) 3) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
      Nat.sub_zero, Nat.reduceSub, h₀, h₁, t₀, mul_one]
  rw [← threefold_identity (s := s) h₂ h₃ t₁ t₂ t₃, ← hs,
    euler_eq_evenIntegral E X e N hf P hP]
  exact (evenIntegral_natCast_mul E X e 24 _).symm

omit hP in
include hf in
/-- Riemann–Roch on threefolds for a line bundle given by a presentation of rank one. -/
theorem threefold_riemannRoch_rankOne {V : X → Type} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace (H 1) V)] (e : E ≃L[ℂ] (Fin 3 → ℂ))
    (P : HolBundle.Presentation (coordinateAtlas E X e) V 1)
    (hP : changeBase E X e N ≅ P.sheaf) :
    24 * (moduleEulerChar N : ℚ) = evenIntegral E X e
      (4 * bundleChern P 1 ^ 3 + 6 * tangentChern E X e 1 * bundleChern P 1 ^ 2 +
        2 * (tangentChern E X e 1 ^ 2 + tangentChern E X e 2) * bundleChern P 1 +
        tangentChern E X e 1 * tangentChern E X e 2) := by
  rw [threefold_riemannRoch E X N hf e P hP, bundleChern_eq_zero P (k := 2) (by norm_num),
    bundleChern_eq_zero P (k := 3) (by norm_num), Nat.cast_one, one_mul, mul_zero, mul_zero,
    mul_zero, sub_zero, sub_zero, add_zero]

/-- The Chern classes of a locally free sheaf are those of the bundle recovered from its local
frames in the coordinates `e`. By `sheafChern_eq_bundleChern` they do not depend on the local
frames. Independence of `e` is not proved here. -/
def sheafChern (k : ℕ) : SingularEvenCohomology ℚ X := bundleChern (framedBundle E X e N hf).data k

include hP in
/-- The classes of the sheaf are those of any bundle with this sheaf of sections. In particular
they do not depend on the local frames. -/
theorem sheafChern_eq_bundleChern (k : ℕ) : sheafChern E X e N hf k = bundleChern P k :=
  bundleChern_eq_of_sheafIso _ P ((framedBundleIso E X e N hf).symm.trans hP) k

omit hP in
/-- Riemann–Roch on threefolds with the sheaf and its local frames as the only data. -/
theorem threefold_riemannRoch_sheaf (e : E ≃L[ℂ] (Fin 3 → ℂ)) :
    24 * (moduleEulerChar N : ℚ) = evenIntegral E X e
      (4 * (sheafChern E X e N hf 1 ^ 3 - 3 * sheafChern E X e N hf 1 * sheafChern E X e N hf 2 +
          3 * sheafChern E X e N hf 3) +
        6 * tangentChern E X e 1 * (sheafChern E X e N hf 1 ^ 2 - 2 * sheafChern E X e N hf 2) +
        2 * (tangentChern E X e 1 ^ 2 + tangentChern E X e 2) * sheafChern E X e N hf 1 +
        r * (tangentChern E X e 1 * tangentChern E X e 2)) :=
  threefold_riemannRoch E X N hf e _ (framedBundleIso E X e N hf)

end IndexInterop
