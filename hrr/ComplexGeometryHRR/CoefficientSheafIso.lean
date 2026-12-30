module

public import ComplexGeometryHRR.SheafCharacteristicNumber
public import ANNS.ChapterIII.BundleSheafIso

@[expose] public section

/-! A holomorphic isomorphism of section sheaves determines a continuous
isomorphism of the original coefficient bundles. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r s : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)]
  {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace (H s) W)]
  (P : HolBundle.Presentation A V r) (Q : HolBundle.Presentation A W s)

/-- A holomorphic bundle isomorphism is a continuous isomorphism of the
same topological fibers. -/
def coefficientIso (d : P.Iso Q) :
    letI := modelTopology (H r) V
    letI := modelTopology (H s) W
    AtiyahSinger.ComplexBundle.Iso V W := by
  letI := modelTopology (H r) V
  letI := modelTopology (H s) W
  let Hm := (P.totalIso Q d).toHomeomorph
  let eV : TotalSpace Unit V ≃ₜ TotalSpace (H r) V :=
    { toEquiv := unitTotalEquiv (H r) V
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let eW : TotalSpace Unit W ≃ₜ TotalSpace (H s) W :=
    { toEquiv := unitTotalEquiv (H s) W
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  refine { linearEquiv := d.val, continuous_total := ?_, continuous_symm := ?_ }
  · exact eW.symm.continuous.comp (Hm.continuous.comp eV.continuous)
  · exact eV.symm.continuous.comp (Hm.symm.continuous.comp eW.continuous)

variable [T2Space X] [CompactSpace X]
/-- Isomorphic section sheaves give the same geometric coefficient K class. -/
theorem coefficient_class_of_sheafIso (d : P.sheaf ≅ Q.sheaf) :
    coefficient_class P = coefficient_class Q := by
  let := modelTopology (H r) V
  let := modelTopology (H s) W
  let := coefficient_finite P
  let := coefficient_finite Q
  exact kZeroClass_eq_of_iso (coefficientIso P Q ((P.isoEquiv Q) d))

end IndexInterop
