module

import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductBasis
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductConstant
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber

/-!
# Single-fiber detection over a connected regular open set
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

variable (hp : IsProperMap p) (h : HasProductBasis p U)

include hp h

/-- One may choose a single neighborhood on which any zero of the
given section forces vanishing on the whole neighborhood. -/
theorem exists_detection_neighborhood (s : S (constantImage p P 1).obj U) (a : U) :
    ∃ (V : Opens B) (e : V ≤ U), a.val ∈ V ∧ ∀ (b : B) (hb : b ∈ V),
      constantValue p J hp b (e hb) s = 0 → res _ e s = 0 := by
  obtain ⟨W, w, ha, z, hz⟩ := exists_local_project p J s a.val a.property
  obtain ⟨V, v, hv, hc, ⟨t⟩⟩ := h w ⟨a.val, ha⟩
  let e : V ≤ U := v.trans w
  let z' := res _ (show Opens.comap p V ≤ Opens.comap p W from fun _ hx ↦ v hx) z
  have hz' : project p J V z' = res _ e s := by
    rw [project_res p J v, hz, res_res]
  refine ⟨V, e, hv, ?_⟩
  intro b hb hzero
  let : ContractibleSpace V := hc
  let : ParacompactSpace ↥(p ⁻¹' (V : Set B)) := paracompact_open (Opens.comap p V)
  have hval : BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := V) ⟨b, hb⟩)) P 1
      (openClass J (Opens.comap p V) z') = 0 := by
    rw [← constantValue_constantTubeEdge p J V hp b hb, constantTubeEdge_openClass, hz', constantValue_res]
    exact hzero
  have hclass : openClass J (Opens.comap p V) z' = 0 := by
    apply (t.injective_pullConstant_inclusionInTube P
      (locallyContractible_open (Opens.comap p V)) ⟨b, hb⟩ 1)
    simpa only [map_zero] using hval
  rw [← hz', ← constantTubeEdge_openClass, hclass, map_zero]

theorem isClopen_constantValue_zero (s : S (constantImage p P 1).obj U) :
    IsClopen {b : U | constantValue p J hp b.val b.property s = 0} := by
  let A : Set U := {b : U | constantValue p J hp b.val b.property s = 0}
  have hlocal (a : U) : ∃ V : Opens B, ∃ e : V ≤ U, a.val ∈ V ∧
      ∀ b : U, b.val ∈ V → (b ∈ A ↔ a ∈ A) := by
    obtain ⟨V, e, ha, hd⟩ := exists_detection_neighborhood p J hp h s a
    refine ⟨V, e, ha, ?_⟩
    intro b hb
    constructor
    · intro hzero
      have hs := hd b.val hb hzero
      change constantValue p J hp a.val a.property s = 0
      rw [← constantValue_res p J hp a.val e ha s, hs, map_zero]
    · intro hzero
      have hs := hd a.val ha hzero
      change constantValue p J hp b.val b.property s = 0
      rw [← constantValue_res p J hp b.val e hb s, hs, map_zero]
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨V, e, hv, hd⟩ := hlocal a
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hv] with b hb
    exact (hd b hb).mpr ha
  have hc : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨V, e, hv, hd⟩ := hlocal a
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hv] with b hb hzero
    exact ha ((hd b hb).mp hzero)
  exact ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩

theorem injective_constantValue [PreconnectedSpace U] (a : U) :
    Function.Injective (constantValue p J hp a.val a.property) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have hA := isClopen_constantValue_zero p J hp h s
  have hnonempty : {b : U | constantValue p J hp b.val b.property s = 0}.Nonempty := ⟨a, hs⟩
  have hAuniv := hA.eq_univ hnonempty
  apply constantValue_ext p J hp
  intro b hb
  have hb' : (⟨b, hb⟩ : U) ∈ {b : U | constantValue p J hp b.val b.property s = 0} := by
    rw [hAuniv]
    trivial
  change constantValue p J hp b hb s = 0 at hb'
  simpa only [map_zero] using hb'

end DirectImage

end ComplexGeometry
