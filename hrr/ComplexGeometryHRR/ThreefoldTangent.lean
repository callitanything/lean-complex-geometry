module

public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Comparison.ANNS.TensorBaseChange
public import ComplexGeometry.Sheaf.Module.Tensor.LocalFrames
public import ComplexGeometryHRR.TangentSheafIso
public import ComplexGeometryHRR.TensorPresentation
public import ComplexGeometryHRR.ThreefoldLine

@[expose] public section

/-!
# Riemann–Roch for the twisted tangent sheaf of a threefold

With `ℓ = c₁(L)` and `t_i = c_i(T_X)`,

`24 χ(T_X ⊗ L) = ∫ 12ℓ³ + 30t₁ℓ² + (30t₁² - 18t₂)ℓ + 12t₁³ - 19t₁t₂ + 12t₃`.

The Chern character is multiplicative, so the Chern classes of the product are not needed.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison
open scoped ContDiff Manifold

/-- The polynomial identity behind the formula for the twisted tangent sheaf. -/
theorem twistedTangent_identity {Y : Type} [TopologicalSpace Y]
    {t₁ t₂ t₃ l a₂ a₃ b₂ b₃ d₁ d₂ d₃ : SingularEvenCohomology ℚ Y}
    (ha₂ : 2 * a₂ = t₁ ^ 2 - 2 * t₂) (ha₃ : 6 * a₃ = t₁ ^ 3 - 3 * t₁ * t₂ + 3 * t₃)
    (hb₂ : 2 * b₂ = l ^ 2) (hb₃ : 6 * b₃ = l ^ 3)
    (hd₁ : 2 * d₁ = t₁) (hd₂ : 12 * d₂ = t₁ ^ 2 + t₂) (hd₃ : 24 * d₃ = t₁ * t₂) :
    24 * (3 * d₃ + (3 * l + t₁) * d₂ + (3 * b₂ + t₁ * l + a₂) * d₁ +
        (3 * b₃ + t₁ * b₂ + a₂ * l + a₃)) =
      12 * l ^ 3 + 30 * t₁ * l ^ 2 + (30 * t₁ ^ 2 - 18 * t₂) * l +
        12 * t₁ ^ 3 - 19 * (t₁ * t₂) + 12 * t₃ := by
  linear_combination 3 * hd₃ + 2 * (3 * l + t₁) * hd₂ + 12 * (3 * b₂ + t₁ * l + a₂) * hd₁ +
    30 * t₁ * hb₂ + 12 * hb₃ + (6 * t₁ + 12 * l) * ha₂ + 4 * ha₃

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {ι : Type*} (L : LineCocycle E X ι)

/-- The tensor product of the holomorphic tangent bundle with a line bundle. -/
abbrev twistedTangentBundle : HolBundle.Object (coordinateAtlas E X e) (n * 1) :=
  Tensor.bundle (Tangent.bundle (pure E X e)).data (bundle E X e L).data

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The sheaf `T_X ⊗ L` is the sheaf of sections of the tensor product of the bundles. -/
def twistedTangentIso :
    changeBase E X e (moduleTensor (tangentSheaf E X) L.moduleSheaf) ≅
      (twistedTangentBundle E X e L).data.sheaf :=
  (baseChangeTensorIso E X e (tangentSheaf E X) L.moduleSheaf).symm ≪≫
    (RankDescent.tensorSecond (X := InternalHom.space (coordinateAtlas E X e).functions)
      (changeBase E X e (tangentSheaf E X))).mapIso (bundleIso E X e L) ≪≫
    (Modules.tensor (X := InternalHom.space (coordinateAtlas E X e).functions)
      (bundle E X e L).sheaf).mapIso (tangentSheafIso E X e) ≪≫
    Tensor.iso (Tangent.bundle (pure E X e)).data (bundle E X e L).data

/-- The sheaf `T_X ⊗ L` has local frames of rank `dim X`, written `dim X * 1`. -/
theorem hasLocalFrames_twistedTangent : HolomorphicModule.HasLocalFrames
    (moduleTensor (tangentSheaf E X) L.moduleSheaf) (Module.finrank ℂ E * 1) :=
  (hasLocalFrames_tangentSheaf E X).moduleTensor L.hasLocalFrames

variable [T2Space X] [CompactSpace X]

/-- **Riemann–Roch for the twisted tangent sheaf of a threefold**, with the denominator cleared.
The left side does not involve the coordinates `e`, so the value of the integral does not depend
on them. That each Chern number is independent of `e` is not proved here. The manifold need not
be connected. If it is, `lineChern` is the class of the exponential sequence, by
`lineChern_eq_firstChernLift`. -/
theorem threefold_riemannRoch_twistedTangent (e : E ≃L[ℂ] (Fin 3 → ℂ)) :
    24 * (moduleEulerChar (moduleTensor (tangentSheaf E X) L.moduleSheaf) : ℚ) =
      evenIntegral E X e
        (12 * lineChern E X L ^ 3 + 30 * tangentChern E X e 1 * lineChern E X L ^ 2 +
          (30 * tangentChern E X e 1 ^ 2 - 18 * tangentChern E X e 2) * lineChern E X L +
          12 * tangentChern E X e 1 ^ 3 - 19 * (tangentChern E X e 1 * tangentChern E X e 2) +
          12 * tangentChern E X e 3) := by
  let P := (Tangent.bundle (pure E X e)).data
  let Q := (bundle E X e L).data
  have hQ : bundleChern Q 1 = lineChern E X L :=
    bundleChern_one_eq_indexChern E X e L Q (bundleIso E X e L)
  obtain ⟨a₀, a₁, a₂, a₃⟩ := classCharacter_bundle P
  obtain ⟨b₀, b₁, b₂, b₃⟩ := classCharacter_bundle Q
  obtain ⟨d₀, d₁, d₂⟩ := tangentTodd_low E X e
  have d₃ := twentyFour_mul_tangentTodd_three E X e
  rw [bundleChern_tangent] at a₁
  rw [bundleChern_tangent, bundleChern_tangent] at a₂
  rw [bundleChern_tangent, bundleChern_tangent, bundleChern_tangent] at a₃
  rw [hQ] at b₁
  rw [hQ, bundleChern_eq_zero Q (k := 2) (by norm_num), mul_zero, sub_zero] at b₂
  rw [hQ, bundleChern_eq_zero Q (k := 2) (by norm_num),
    bundleChern_eq_zero Q (k := 3) (by norm_num), mul_zero, mul_zero, sub_zero, add_zero] at b₃
  rw [← twistedTangent_identity a₂ a₃ b₂ b₃ d₁ d₂ d₃,
    euler_eq_evenIntegral E X e _ (hasLocalFrames_twistedTangent E X L)
      (twistedTangentBundle E X e L).data (twistedTangentIso E X e L)]
  refine (evenIntegral_natCast_mul E X e 24 _).symm.trans (congrArg (evenIntegral E X e) ?_)
  refine congrArg₂ (· * ·) (Nat.cast_ofNat (n := 24)) ?_
  rw [coefficient_class_tensor]
  simp only [classCharacter_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero,
    Nat.reduceSub]
  change classCharacter (coefficient_class P) 0 * classCharacter (coefficient_class Q) 0 * _ + _ +
    _ + _ = _
  rw [Nat.cast_ofNat] at a₀
  rw [Nat.cast_one] at b₀
  simp only [P, Q] at *
  rw [a₀, a₁, b₀, b₁, d₀]
  ring

end IndexInterop
