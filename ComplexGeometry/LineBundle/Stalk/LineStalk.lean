module

public import ComplexGeometry.LineBundle.Frame.FrameGerm
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms

/-!
# Local equations and stalks of holomorphic lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms CategoryTheory Opposite Oka.Transfer

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {v w : moduleStalk L.moduleSheaf x}

theorem RepresentsCoeff.add (a : RepresentsCoeff v f) (b : RepresentsCoeff w g) :
    RepresentsCoeff (v+w) (f+g) := by
  obtain ⟨U,hx,s,rfl,hf⟩ := a
  obtain ⟨V,hy,t,rfl,hg⟩ := b
  let W := U ⊓ V
  have i : W ≤ U := inf_le_left
  have j : W ≤ V := inf_le_right
  have hw : x ∈ W := ⟨hx,hy⟩
  refine ⟨W,hw,L.restrictSections i s + L.restrictSections j t, ?_, ?_⟩
  · refine (map_add (moduleGerm L.moduleSheaf hw) (L.restrictSections i s) (L.restrictSections j t)).trans ?_
    exact congrArg₂ (· + ·) (moduleGerm_res (A := L.moduleSheaf) i hw s)
      (moduleGerm_res (A := L.moduleSheaf) j hw t)
  · intro y
    change f y.val + g y.val = _ * ((L.restrictSections i s).val y + (L.restrictSections j t).val y)
    rw [mul_add]
    exact congrArg₂ (· + ·) (hf ⟨y.val,i y.property⟩) (hg ⟨y.val,j y.property⟩)

theorem RepresentsCoeff.smul (a : RepresentsCoeff v f) (c : ℂ) :
    RepresentsCoeff (c • v) (fun y ↦ c * f y) := by
  obtain ⟨U,hx,s,rfl,hf⟩ := a
  let C : HolomorphicFunction E U := ⟨fun _ ↦ c,contMDiff_const⟩
  refine ⟨U,hx,C • s,moduleGerm_scalarEnd (A := L.moduleSheaf) hx c s,?_⟩
  intro y
  change c * f y.val = _
  rw [hf y]
  exact mul_left_comm c _ (s.val y)

/-- The local equation of a section in the frame selected at the point. -/
def sectionGerm (s : L.sections) (x : M) : holomorphicGerms E x :=
  ofFun (L.mem_sections_iff_at_index.mp s.property x)

@[simp] theorem value_sectionGerm (s : L.sections) (x : M) :
    value (sectionGerm s x) = s.val x :=
  L.coeff_indexAt s.val x

theorem RepresentsCoeff.contracted (s : L.sections)
    {v : moduleStalk (L.homLine K).moduleSheaf x} (h : RepresentsCoeff v f) :
    RepresentsCoeff (moduleStalkMap x (contractSection s K).moduleMap v)
      (L.coeff s.val (L.indexAt x) * f) := by
  obtain ⟨U,hx,t,rfl,ht⟩ := h
  let W := U ⊓ L.domain (L.indexAt x)
  have i : W ≤ U := inf_le_left
  have hw : x ∈ W := ⟨hx,L.mem_domain x⟩
  let b := (L.homLine K).restrictSections i t
  refine ⟨W,hw,(contractSection s K).mapOn W b,?_,?_⟩
  · exact (moduleStalkMap_germ (contractSection s K).moduleMap hw b).symm.trans
      (congrArg _ (moduleGerm_res (A := (L.homLine K).moduleSheaf) i hw t))
  · intro y
    have ht' := ht ⟨y.val,i y.property⟩
    change f y.val = (L.factor (L.indexAt y.val) (L.indexAt x) y.val ^ (-1 : ℤ) *
      K.factor (K.indexAt y.val) (K.indexAt x) y.val) * b.val y at ht'
    have hn := L.factor_ne_zero (L.mem_domain y.val) y.property.2
    rw [Pi.mul_apply,ht',Hom.mapOn_apply,contractSection_apply,coeff,zpow_neg,zpow_one]
    field_simp

def stalkCoeff (v : moduleStalk L.moduleSheaf x) : holomorphicGerms E x :=
  ofFun (exists_representsCoeff v).choose_spec.1

theorem RepresentsCoeff.stalkCoeff_eq (a : RepresentsCoeff v f)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) : stalkCoeff v = ofFun hf :=
  (ofFun_eq_iff _ _).mpr ((exists_representsCoeff v).choose_spec.2.eventuallyEq a)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- A preferred frame identifies the stalk of the line with the holomorphic local ring. -/
def stalkEquiv (L : LineCocycle E M ι) (x : M) :
    moduleStalk L.moduleSheaf x ≃ₗ[ℂ] holomorphicGerms E x where
  toFun := stalkCoeff
  map_add' v w := by
    obtain ⟨f,hf,a⟩ := exists_representsCoeff v
    obtain ⟨g,hg,b⟩ := exists_representsCoeff w
    rw [(a.add b).stalkCoeff_eq (hf.add hg),a.stalkCoeff_eq hf,b.stalkCoeff_eq hg]
    rfl
  map_smul' c v := by
    obtain ⟨f,hf,a⟩ := exists_representsCoeff v
    rw [(a.smul c).stalkCoeff_eq (contMDiffAt_const.mul hf),a.stalkCoeff_eq hf]
    rfl
  invFun z := (exists_stalk_with_coeff L (exists_rep z).choose_spec.choose).choose
  left_inv v := by
    have hp := (exists_rep (stalkCoeff v)).choose_spec.choose_spec
    exact ((exists_stalk_with_coeff L (exists_rep (stalkCoeff v)).choose_spec.choose).choose_spec).eq
      (exists_representsCoeff v).choose_spec.2 ((ofFun_eq_iff _ _).mp hp)
  right_inv z :=
    ((exists_stalk_with_coeff L (exists_rep z).choose_spec.choose).choose_spec.stalkCoeff_eq
      (exists_rep z).choose_spec.choose).trans (exists_rep z).choose_spec.choose_spec

theorem stalkEquiv_contractSection (s : L.sections)
    (v : moduleStalk (L.homLine K).moduleSheaf x) :
    K.stalkEquiv x (moduleStalkMap x (contractSection s K).moduleMap v) =
      sectionGerm s x * (L.homLine K).stalkEquiv x v := by
  obtain ⟨f,hf,a⟩ := exists_representsCoeff v
  change stalkCoeff _ = _ * stalkCoeff v
  rw [(a.contracted s).stalkCoeff_eq ((L.mem_sections_iff_at_index.mp s.property x).mul hf),
    a.stalkCoeff_eq hf]
  rfl

end LineCocycle

end ComplexGeometry
