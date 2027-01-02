module

public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Comparison.ANNS.TensorBaseChange
public import ComplexGeometry.Sheaf.Module.Tensor.LocalFrames
public import ComplexGeometry.Sheaf.HolomorphicDeRham.TangentSheaf
import ComplexGeometryHRR.TangentSheafIso
public import ComplexGeometryHRR.TensorPresentation
public import ComplexGeometryHRR.ThreefoldLine
import ComplexGeometry.LineBundle.Sheaf.LocalFrames
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.EvenCohomologyRing

public section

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

/-- On a complex manifold, the tangent sheaf tensored with a line bundle has local frames of
rank `dim X * 1`. The manifold and its model lie in `Type` for the sheaf construction. -/
theorem hasLocalFrames_twistedTangent : HolomorphicModule.HasLocalFrames
    (moduleTensor (tangentSheaf E X) L.moduleSheaf) (Module.finrank ℂ E * 1) :=
  (hasLocalFrames_tangentSheaf E X).moduleTensor L.hasLocalFrames

variable [T2Space X] [CompactSpace X]


end IndexInterop
