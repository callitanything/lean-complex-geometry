module

public import ComplexGeometryHRR.TopChernNumber
public import ComplexGeometryHRR.SheafChernCoordinates
public import ComplexGeometryHRR.ThreefoldLine
public import ComplexGeometryHRR.ThreefoldTangent
import ComplexGeometryHRR.TangentSheafIso
public import ComplexGeometry.LineBundle.Sheaf.LocalFrames
public import ComplexGeometry.Sheaf.HolomorphicDeRham.TangentSheaf

public section

/-!
# Coordinate-free Riemann–Roch formulas for complex threefolds
-/

noncomputable section

namespace IndexInterop

open ComplexGeometry ComplexGeometry.ANNSComparison CategoryTheory
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {ι : Type*} (L : LineCocycle E X ι)

/-- The first Chern class of the sheaf of sections of a line bundle is its line Chern class on
a compact Hausdorff complex manifold. -/
theorem sheafChern_one_line :
    sheafChern E X L.moduleSheaf L.hasLocalFrames 1 = lineChern E X L :=
  bundleChern_one_eq_indexChern E X (modelCoordinates E) L _
    (framedBundleIso E X (modelCoordinates E) L.moduleSheaf L.hasLocalFrames)

/-- On a compact Hausdorff complex manifold, the Chern class of the tangent sheaf agrees
with the corresponding class of the holomorphic tangent bundle. -/
theorem sheafChern_tangent (k : ℕ) :
    sheafChern E X (tangentSheaf E X) (hasLocalFrames_tangentSheaf E X) k =
      tangentChern E X k := by
  exact (sheafChern_eq_bundleChern E X (modelCoordinates E) (tangentSheaf E X)
    (hasLocalFrames_tangentSheaf E X) _ (tangentSheafIso E X (modelCoordinates E)) k).trans
      (bundleChern_tangent E X (modelCoordinates E) k)

end IndexInterop

namespace IndexInterop

open ComplexGeometry ComplexGeometry.ANNSComparison CategoryTheory
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X]
variable (d : Module.finrank ℂ E = 3)
local notation "t" => tangentChern E X (hE := Module.finite_of_finrank_eq_succ d)

/-- On a compact Hausdorff complex threefold, the structure-sheaf Euler characteristic is
one twenty-fourth of the integral of the product of the first two tangent Chern classes. -/
theorem structureEulerChar_threefold :
    (structureEulerChar E X : ℚ) =
      1 / 24 * evenIntegral E X (hE := Module.finite_of_finrank_eq_succ d)
        (t 1 *
          t 2) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let e : E ≃L[ℂ] (Fin 3 → ℂ) := d ▸ modelCoordinates E
  rw [evenIntegral_eq_inCoordinates E X e, tangentChern_eq_inCoordinates E X e 1,
    tangentChern_eq_inCoordinates E X e 2]
  rw [← threefold_riemannRoch_structure E X e]
  ring

/-- Riemann–Roch for a line bundle on a compact Hausdorff complex threefold, with the
cohomological denominator cleared. -/
theorem threefold_riemannRoch_line
    {ι : Type*} (L : LineCocycle E X ι) :
    24 * (L.holomorphicEulerChar : ℚ) =
      evenIntegral E X (hE := Module.finite_of_finrank_eq_succ d)
        (4 * lineChern E X L ^ 3 +
          6 * t 1 * lineChern E X L ^ 2 +
          2 * (t 1 ^ 2 +
            t 2) * lineChern E X L +
          t 1 *
            t 2) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let e : E ≃L[ℂ] (Fin 3 → ℂ) := d ▸ modelCoordinates E
  rw [evenIntegral_eq_inCoordinates E X e]
  simp only [tangentChern_eq_inCoordinates E X e]
  have h := threefold_riemannRoch_rankOne E X L.moduleSheaf L.hasLocalFrames e _
    (framedBundleIso E X e L.moduleSheaf L.hasLocalFrames)
  have hc : bundleChern (framedBundle E X e L.moduleSheaf L.hasLocalFrames).data 1 =
      lineChern E X L :=
    bundleChern_one_eq_indexChern E X e L _ (framedBundleIso E X e L.moduleSheaf L.hasLocalFrames)
  rw [hc] at h
  exact h

/-- Riemann–Roch for the tangent sheaf tensored with a line bundle on a compact Hausdorff
complex threefold, with the cohomological denominator cleared. -/
theorem threefold_riemannRoch_twistedTangent
    {ι : Type*} (L : LineCocycle E X ι) :
    24 * (moduleEulerChar (moduleTensor (tangentSheaf E X) L.moduleSheaf) : ℚ) =
      evenIntegral E X (hE := Module.finite_of_finrank_eq_succ d)
        (12 * lineChern E X L ^ 3 +
          30 * t 1 * lineChern E X L ^ 2 +
          (30 * t 1 ^ 2 -
            18 * t 2) * lineChern E X L +
          12 * t 1 ^ 3 -
          19 * (t 1 *
            t 2) +
          12 * t 3) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let e : E ≃L[ℂ] (Fin 3 → ℂ) := d ▸ modelCoordinates E
  rw [evenIntegral_eq_inCoordinates E X e]
  simp only [tangentChern_eq_inCoordinates E X e]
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
  refine (evenIntegral_natCast_mul E X e 24 _).symm.trans (congrArg (evenIntegralInCoordinates E X e) ?_)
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

variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {r : ℕ}
variable (hf : HolomorphicModule.HasLocalFrames N r)
local notation "c" => sheafChern E X (hE := Module.finite_of_finrank_eq_succ d) N hf

/-- Riemann–Roch for a locally free sheaf on a compact Hausdorff complex threefold. The
coefficient `r` is the rank of the supplied local frames. -/
theorem threefold_riemannRoch_sheaf :
    24 * (moduleEulerChar N : ℚ) = evenIntegral E X (hE := Module.finite_of_finrank_eq_succ d)
      (4 * ((c 1) ^ 3 - 3 * (c 1) * (c 2) +
          3 * (c 3)) +
        6 * (t 1) * ((c 1) ^ 2 - 2 * (c 2)) +
        2 * ((t 1) ^ 2 + (t 2)) * (c 1) +
        r * ((t 1) * (t 2))) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let e : E ≃L[ℂ] (Fin 3 → ℂ) := d ▸ modelCoordinates E
  rw [evenIntegral_eq_inCoordinates E X e]
  simp only [tangentChern_eq_inCoordinates E X e, sheafChern_eq_inCoordinates E X N hf e]
  exact threefold_riemannRoch E X N hf e _ (framedBundleIso E X e N hf)

end IndexInterop
