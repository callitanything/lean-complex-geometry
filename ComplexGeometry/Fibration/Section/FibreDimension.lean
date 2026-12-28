module

public import ComplexGeometry.Fibration.RegularFibre.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus

/-!
# Dimensions of sections of a restricted line bundle

Compare both signs of a pluricanonical power on the same regular
fibre. The input line in the dimension function lives on the total space.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

/-- The dimension of sections on the whole fibre after restriction. -/
def fibreSectionDimension {ι : Type*} (L : LineCocycle E M ι) (b : B) : ℕ :=
  let A := regularFibreAtlas e hp b (fun x _ ↦ hd x)
  letI := A.chartedSpace
  letI := A.isManifold
  finrank ℂ (L.pullback A.contMDiff_val).sections

theorem fibreSectionDimension_canonical (m : ℤ) (b : B) :
    fibreSectionDimension e hp hd ((canonicalLine E M).power m) b =
    (let A := regularFibreAtlas e hp b (fun x _ ↦ hd x)
     letI := A.chartedSpace
     letI := A.isManifold
     finrank ℂ (canonicalPower F ↥(p ⁻¹' {b}) m)) := by
  let A := regularFibreAtlas e hp b (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  exact ((regularFibreAdjunction e hp b (fun x _ ↦ hd x)).power m).finrank_eq

variable [T2Space M] (b : B) [CompactSpace ↥(p ⁻¹' {b})] [ConnectedSpace ↥(p ⁻¹' {b})]

theorem fibreOrder_dvd_iff_both_pos (m : ℤ) :
    (fibreOrder e hp hd b : ℤ) ∣ m ↔
      0 < fibreSectionDimension e hp hd ((canonicalLine E M).power m) b ∧
      0 < fibreSectionDimension e hp hd ((canonicalLine E M).power (-m)) b := by
  let A := regularFibreAtlas e hp b (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  rw [fibreSectionDimension_canonical, fibreSectionDimension_canonical]
  change (canonicalOrder F ↥(p ⁻¹' {b}) : ℤ) ∣ m ↔ _
  exact (mem_trivialDegrees_iff_order_dvd F ↥(p ⁻¹' {b}) m).symm.trans
    (mem_trivialDegrees_iff_both_pos F ↥(p ⁻¹' {b}) m)

omit [T2Space M] in
theorem fibreSectionDimension_canonical_of_order (h : 0 < fibreOrder e hp hd b) (m : ℤ) :
    fibreSectionDimension e hp hd ((canonicalLine E M).power m) b =
      if (fibreOrder e hp hd b : ℤ) ∣ m then 1 else 0 := by
  let A := regularFibreAtlas e hp b (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  rw [fibreSectionDimension_canonical]
  change finrank ℂ (canonicalPower F ↥(p ⁻¹' {b}) m) =
    if (canonicalOrder F ↥(p ⁻¹' {b}) : ℤ) ∣ m then 1 else 0
  exact finrank_canonicalPower_of_order F ↥(p ⁻¹' {b}) h m

end ComplexGeometry
