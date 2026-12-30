module

public import ComplexGeometry.Analysis.Dolbeault.ProductSections
public import ComplexGeometry.Analysis.FrechetHodge.FiniteForms

/-! # The Dolbeault operator on smooth parity sections -/

@[expose] public noncomputable section

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.FrechetHodge
open ANNS.ChapterIII.ComplexTangent ComplexGeometry.FrechetOperator ComplexGeometry.DolIndex
open HolBundle.Presentation

namespace ComplexGeometry.DolCoordinates

/-- A Euclidean coordinate model of the finite-dimensional product. -/
def euclideanModelEquiv {n r : ℕ} {I : Type} [Fintype I] (p : ℕ) (q : I → ℕ) :
    EuclideanSpace ℂ (Fin (Module.finrank ℂ (ProductModel (n := n) (r := r) p q))) ≃L[ℂ]
      ProductModel (n := n) (r := r) p q :=
  (EuclideanSpace.equiv _ ℂ).trans (Module.finBasis ℂ (ProductModel (n := n) (r := r) p q)).equivFun.symm.toContinuousLinearEquiv

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)
  {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
  (eo : Fo ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))

/-- The actual even-to-odd Dolbeault operator transported to smooth bundle sections. -/
def sectionOperator :
    smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee →ₗ[ℂ]
      smoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i + 1) eo :=
  (formsEquivSmoothSections b P p _ eo).toLinearMap.comp
    ((DolFinite.finiteFormOperator g h p).comp
      (formsEquivSmoothSections b P p _ ee).symm.toLinearMap)

/-- The section operator is the finite form operator in the chosen coordinates. -/
theorem sectionOperator_apply (u : smoothSections b P p
    (fun i : Fin (n+1) ↦ evenDegree i) ee) :
    sectionOperator b P g h p ee eo u =
      formsEquivSmoothSections b P p _ eo
        (DolFinite.finiteFormOperator g h p ((formsEquivSmoothSections b P p _ ee).symm u)) := rfl

/-- Its index agrees with the original operator on all smooth forms. -/
theorem sectionOperator_index :
    (sectionOperator b P g h p ee eo).index = (operator (complex g h p)).index := by
  let a := (formsEquivSmoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i) ee).symm.trans
    (DolFinite.evenFormEquiv g h p).symm
  let z := (DolFinite.oddFormEquiv g h p).trans
    (formsEquivSmoothSections b P p (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)
  let : FiniteDimensional ℂ (operator (complex g h p)).ker := kernel_finite g h p
  let : FiniteDimensional ℂ (OddForms (complex g h p) ⧸ (operator (complex g h p)).range) :=
    cokernel_finite g h p
  change (z.toLinearMap.comp ((operator (complex g h p)).comp a.toLinearMap)).index = _
  exact index_transport _ a z

theorem sectionOperator_finiteForm_index :
    (sectionOperator b P g h p ee eo).index = (DolFinite.finiteFormOperator g h p).index := by
  rw [sectionOperator_index, DolFinite.finiteFormOperator_index]

theorem sectionOperator_index_eq_sum :
    (sectionOperator b P g h p ee eo).index = ∑ q ∈ Finset.range (n+1),
      (-1 : ℤ)^q * (Module.finrank ℂ (Dolbeault.Dol P p q) : ℤ) := by
  rw [sectionOperator_index, DolIndex.index_eq_sum]

/-- The parity operator with chosen finite-dimensional Euclidean models. -/
def euclideanSectionOperator := sectionOperator b P g h p
  (euclideanModelEquiv (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
  (euclideanModelEquiv (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))

theorem euclideanSectionOperator_index :
    (euclideanSectionOperator b P g h p).index = (DolFinite.finiteFormOperator g h p).index :=
  sectionOperator_finiteForm_index b P g h p _ _

end ComplexGeometry.DolCoordinates
