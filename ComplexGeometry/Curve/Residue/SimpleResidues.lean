module

import ComplexGeometry.LineBundle.Canonical.PullbackCanonicalHom
import ComplexGeometry.Curve.Residue.TwoPointResidues
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Manifold.Open.OpenInclusion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Residue sum for maps into torsion lines on possibly disconnected compact curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι}
  [T2Space B] [CompactSpace B]

theorem IsTorsion.degree_zero [ConnectedSpace B] (h : L.IsTorsion) : L.degree = 0 := by
  obtain ⟨m,hm,ht⟩ := h
  have he := ht.degree_eq_zero
  rw [degree_power] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

variable (hL : L.IsTorsion) {w : (canonicalLine ℂ B).Hom L}
  (hw : ∀ x, w.val x = 0 → sectionDifferential w x 1 ≠ 0)

include hL hw

theorem existsUnique_residue_partner (t : L.sections) {b : B} (hb : w.val b = 0) :
    ∃! c, c ∈ connectedComponent b ∧ w.val c = 0 ∧ c ≠ b ∧
      t.val b / sectionDifferential w b 1 + t.val c / sectionDifferential w c 1 = 0 := by
  let := ChartedSpace.locallyConnectedSpace ℂ B
  let U : Opens B := ⟨connectedComponent b,isOpen_connectedComponent⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let a : U := ⟨b,mem_connectedComponent⟩
  have hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (Subtype.val : U → B) :=
    isLocalDiffeomorph_openVal 𝓘(ℂ) U
  let w' := pullbackCanonicalHom hf w
  have hd := (hL.pullback hf.contMDiff).degree_zero
  have hz (x : U) : w'.val x = 0 ↔ w.val x.val = 0 := pullbackCanonicalHom_zero_iff hf w x
  have hs (x : U) (hx : w'.val x = 0) : sectionDifferential w' x 1 ≠ 0 := by
    rw [sectionDifferential_pullbackCanonicalHom hf w x ((hz x).mp hx)]
    exact hw _ ((hz x).mp hx)
  have ha := (hz a).mpr hb
  obtain ⟨c,hac,he⟩ := (two_zeros_of_simple hd hs ha).2
  have hc : w'.val c = 0 := by
    show c ∈ {x | w'.val x = 0}
    rw [he]
    simp
  have hc' := (hz c).mp hc
  have hh := two_point_residues hd hs (L.pullbackSections hf.contMDiff t) ha hc hac
  rw [sectionDifferential_pullbackCanonicalHom hf w a hb,
    sectionDifferential_pullbackCanonicalHom hf w c hc'] at hh
  refine ⟨c.val,⟨c.property,hc',fun h ↦ hac (Subtype.ext h.symm),hh⟩,?_⟩
  rintro y ⟨hy,hy',hne,_⟩
  let z : U := ⟨y,hy⟩
  have hm : z ∈ {x | w'.val x = 0} := (hz z).mpr hy'
  rw [he,mem_insert_iff,mem_singleton_iff] at hm
  exact congrArg Subtype.val (hm.resolve_left (fun h ↦ hne (congrArg Subtype.val h)))

theorem sum_simple_residues (t : L.sections) (T : Finset B) (hT : ∀ b, b ∈ T ↔ w.val b = 0) :
    ∑ b ∈ T, t.val b / sectionDifferential w b 1 = 0 := by
  classical
  have he (b : B) (hb : b ∈ T) := existsUnique_residue_partner hL hw t ((hT b).mp hb)
  let p (b : B) (hb : b ∈ T) := (he b hb).exists.choose
  have hp (b : B) (hb : b ∈ T) := (he b hb).exists.choose_spec
  refine Finset.sum_involution p (fun b hb ↦ (hp b hb).2.2.2) (fun b hb _ ↦ (hp b hb).2.2.1)
    (fun b hb ↦ (hT _).mpr (hp b hb).2.1) ?_
  intro b hb
  have hc := hp b hb
  apply (he (p b hb) ((hT _).mpr hc.2.1)).unique (hp (p b hb) ((hT _).mpr hc.2.1))
  refine ⟨?_,(hT _).mp hb,hc.2.2.1.symm,?_⟩
  · rw [← connectedComponent_eq (show p b hb ∈ connectedComponent b from hc.1)]
    exact mem_connectedComponent
  · rw [add_comm]
    exact hc.2.2.2

end LineCocycle

end ComplexGeometry
