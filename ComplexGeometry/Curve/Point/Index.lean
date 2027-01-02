module

public import ComplexGeometry.Sheaf.Cohomology.Euler.Index01
import ComplexGeometry.Curve.Point.Sequence
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.Curve.Point.Section
public import ComplexGeometry.LineBundle.Cohomology.Basic

/-!
# Change of the two-term index under a point twist

On a compact smooth curve the two dimensions are finite by the
Cartan–Serre theorem. Only the skyscraper needs higher vanishing.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology Classical
open Module

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}

/-- The difference between the dimensions of global sections and first cohomology. -/
def index01 (L : LineCocycle ℂ B ι) : ℤ := moduleIndex01 L.moduleSheaf

theorem index01_eq (L : LineCocycle ℂ B ι) :
    L.index01 = (finrank ℂ L.sections : ℤ) - finrank ℂ (L.cohomology 1) := by
  unfold index01 moduleIndex01
  rw [L.cohomologyZero.finrank_eq]

theorem Iso.index01_eq (e : L.Iso K) : L.index01 = K.index01 := by
  exact moduleIndex01_eq_of_iso e.moduleIso

theorem index01_eq_of_picardClass (h : L.picardClass = K.picardClass) :
    L.index01 = K.index01 := by
  obtain ⟨e⟩ := (picardClass_eq_iff L K).mp h
  exact e.index01_eq

variable [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  {s : L.sections} {b : B}

theorem IsPointSection.index01_eq_add (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    K.index01 = (L.homLine K).index01 + 1 := by
  let S := h.pointSequence K
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 0) :=
    (L.homLine K).finiteDimensional_cohomology 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 1) :=
    (L.homLine K).finiteDimensional_cohomology 1
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 0) := K.finiteDimensional_cohomology 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 1) := K.finiteDimensional_cohomology 1
  exact moduleIndex01_add_one (S := S) (h.shortExact_pointSequence K)
    (K.finrank_cohomology_pointModule_zero b) (K.subsingleton_cohomology_pointModule b 0)

theorem IsPointSection.index01_tensor (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    (K.tensor L).index01 = K.index01 + 1 := by
  have he : (L.homLine (K.tensor L)).picardClass = K.picardClass := by
    simp [homLine, picardClass_tensor, picardClass_dual, mul_left_comm, mul_comm]
  rw [h.index01_eq_add (K.tensor L), index01_eq_of_picardClass he]

end ComplexGeometry.LineCocycle
