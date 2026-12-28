module

public import ComplexGeometry.Fibration.RegularFibre.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame

/-!
# Evaluation of a local family of pluricanonical sections

A nonzero value at one point of a compact connected fibre of finite
canonical order suffices to trivialize that power on a smaller tube.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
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

variable {W : Opens B} (c : W)

/-- Restriction from a tube to the original level set with its embedded atlas. -/
def fibreRestrictionFromTube (m : ℤ) :
    let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    canonicalPower E (fibreTube hp.continuous W) m →ₗ[ℂ] canonicalPower F ↥(p ⁻¹' {c.val}) m :=
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  letI := A.chartedSpace
  letI := A.isManifold
  restrictToFibre e (contMDiff_fibreToTube hp c A.contMDiff_val) (contMDiff_tubeProjection hp W)
      (tubeProjection_fibreToTube hp c)
      (fun x ↦ injective_mfderiv_fibreToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x))
      (fun x ↦ surjective_mfderiv_tubeProjection hp _ (hd x.val)) m

theorem fibreRestrictionFromTube_ne_zero_iff (m : ℤ)
    (s : canonicalPower E (fibreTube hp.continuous W) m) (x : ↥(p ⁻¹' {c.val})) :
    (fibreRestrictionFromTube e hp hd c m s).val x ≠ 0 ↔ s.val (fibreToTube hp c x) ≠ 0 := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  exact restrictToFibre_ne_zero_iff e (contMDiff_fibreToTube hp c A.contMDiff_val)
    (contMDiff_tubeProjection hp W) (tubeProjection_fibreToTube hp c)
    (fun x ↦ injective_mfderiv_fibreToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x))
    (fun x ↦ surjective_mfderiv_tubeProjection hp _ (hd x.val)) m s x

variable [CompactSpace ↥(p ⁻¹' {c.val})] [ConnectedSpace ↥(p ⁻¹' {c.val})]

theorem exists_tube_frame_of_nonzero_restriction (hpr : IsProperMap p)
    (hdc : 0 < fibreOrder e hp hd c.val)
    {m : ℤ} (s : canonicalPower E (fibreTube hp.continuous W) m)
    (hs : fibreRestrictionFromTube e hp hd c m s ≠ 0) :
    ∃ U : Opens B, c.val ∈ U ∧ ∃ hUW : U ≤ W,
      ∀ y, (canonicalPowerRestrict (fibreTube_mono hp.continuous hUW) m s).val y ≠ 0 := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let t := fibreRestrictionFromTube e hp hd c m s
  have ht : (canonicalOrder F ↥(p ⁻¹' {c.val}) : ℤ) ∈ trivialDegrees F ↥(p ⁻¹' {c.val}) :=
    (mem_trivialDegrees_iff_order_dvd F ↥(p ⁻¹' {c.val}) _).mpr (dvd_refl _)
  have hpos : 0 < canonicalOrder F ↥(p ⁻¹' {c.val}) := hdc
  have hne : t.val ≠ 0 := by
    intro h
    apply hs
    apply Subtype.ext
    exact h
  have hn := nowhere_zero_of_torsion hpos ht t.property hne
  apply exists_tube_frame_of_fibre hp.continuous hpr c s
  intro y hy
  have hy' : y ∈ range (fibreToTube hp c) := by
    rw [range_fibreToTube]
    exact hy
  obtain ⟨x, rfl⟩ := hy'
  exact (fibreRestrictionFromTube_ne_zero_iff e hp hd c m s x).mp (hn x)

end ComplexGeometry
