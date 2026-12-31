module
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Coverings from a complete family of germs -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped Topology
namespace ComplexGeometry

variable {X : TopCat} (F : TopCat.Sheaf (Type) X) {ι : Type}
  (U : Opens X) (hU : IsPreconnected (U : Set X))
  (s : ι → F.presheaf.obj (op U))
  (hbij : ∀ x (hx : x ∈ U), Bijective (fun i ↦ F.presheaf.germ U x hx (s i)))

include hU hbij in
/-- A connected open with a complete family of distinct germ branches has unique
extension of each germ to a section over that open. -/
theorem connected_germ_bijective_of_branches (x : X) (hx : x ∈ U) :
    Bijective (F.presheaf.germ U x hx) := by
  classical
  let : PreconnectedSpace U := Subtype.preconnectedSpace hU
  constructor
  · intro t v htv
    let index (t : F.presheaf.obj (op U)) (y : U) : ι :=
      Classical.choose ((hbij y.val y.property).surjective (F.presheaf.germ U y.val y.property t))
    have hindex (t : F.presheaf.obj (op U)) (y : U) :
        F.presheaf.germ U y.val y.property (s (index t y)) = F.presheaf.germ U y.val y.property t :=
      Classical.choose_spec ((hbij y.val y.property).surjective (F.presheaf.germ U y.val y.property t))
    have hlocal (t : F.presheaf.obj (op U)) : IsLocallyConstant (index t) := by
      apply (IsLocallyConstant.iff_eventually_eq (index t)).mpr
      intro y
      obtain ⟨W,hyW,i₁,i₂,he⟩ := F.presheaf.germ_eq y.val y.property y.property t (s (index t y))
        (hindex t y).symm
      have hW : ∀ᶠ z : U in 𝓝 y, z.val ∈ W :=
        ((W.isOpen.preimage continuous_subtypeVal).mem_nhds hyW)
      filter_upwards [hW] with z hz
      apply (hbij z.val z.property).injective
      change F.presheaf.germ U z.val z.property (s (index t z)) =
        F.presheaf.germ U z.val z.property (s (index t y))
      rw [hindex t z]
      rw [← F.presheaf.germ_res_apply i₁ z.val hz t, he,
        F.presheaf.germ_res_apply i₂ z.val hz (s (index t y))]
    let y : U := ⟨x,hx⟩
    have heq : index t y = index v y := (hbij x hx).injective (by
      rw [hindex t y, hindex v y]
      exact htv)
    apply TopCat.Presheaf.section_ext F U t v
    intro z hz
    let w : U := ⟨z,hz⟩
    rw [← hindex t w, ← hindex v w]
    rw [(hlocal t).apply_eq_of_preconnectedSpace w y,
      (hlocal v).apply_eq_of_preconnectedSpace w y, heq]
  · intro g
    obtain ⟨i,hi⟩ := (hbij x hx).surjective g
    exact ⟨s i,hi⟩

/-- A sheaf with a complete system of branches on a connected neighbourhood
of each point has a covering étale projection. -/
theorem etale_covering_of_local_branches
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ IsPreconnected (U : Set X) ∧
      ∃ (ι : Type) (s : ι → F.presheaf.obj (op U)),
        ∀ y (hy : y ∈ U), Bijective (fun i ↦ F.presheaf.germ U y hy (s i))) :
    IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F := F.presheaf)) := by
  apply TopCat.Presheaf.EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨U,hx,hU,ι,s,hbij⟩ := h x
  exact ⟨U,hx,fun y hy ↦ connected_germ_bijective_of_branches F U hU s hbij y hy⟩

end ComplexGeometry
