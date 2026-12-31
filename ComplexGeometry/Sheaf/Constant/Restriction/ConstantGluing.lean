module

public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber

/-!
# Gluing by values on all the fibers of a proper map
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
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space X] (hp : IsProperMap p)

include hp

theorem constantValue_ext {s t : S (constantImage p P 1).obj U}
    (h : ∀ (b : B) (hb : b ∈ U), constantValue p J hp b hb s = constantValue p J hp b hb t) :
    s = t := by
  apply TopCat.Presheaf.section_ext (constantImage p P 1) U
  intro b hb
  apply (properFiberEquiv p J hp b).injective
  exact h b hb

theorem constantValue_eq_zero_iff {b : B} (hb : b ∈ U) (s : S (constantImage p P 1).obj U) :
    constantValue p J hp b hb s = 0 ↔
      ∃ (V : Opens B) (e : V ≤ U), b ∈ V ∧ res _ e s = 0 := by
  constructor
  · intro hs
    change properFiberEquiv p J hp b ((constantPresheaf p P).germ U b hb s) = 0 at hs
    have hg : (constantPresheaf p P).germ U b hb s =
        (constantPresheaf p P).germ U b hb 0 := by
      apply (properFiberEquiv p J hp b).injective
      simpa only [map_zero] using hs
    obtain ⟨V, hV, i, j, he⟩ := (constantPresheaf p P).germ_eq b hb hb _ _ hg
    exact ⟨V, i.le, hV, he.trans (map_zero _)⟩
  · rintro ⟨V, e, hV, hs⟩
    rw [← constantValue_res p J hp b e hV s, hs, map_zero]

theorem existsUnique_constantSection (x : ∀ b : U, fiberCohomology p b.val P)
    (h : ∀ b : U, ∃ (W : Opens B) (e : W ≤ U), b.val ∈ W ∧
      ∃ t : S (constantImage p P 1).obj W,
        ∀ a : W, constantValue p J hp a.val a.property t = x ⟨a.val, e a.property⟩) :
    ∃! s : S (constantImage p P 1).obj U, ∀ b : U,
      constantValue p J hp b.val b.property s = x b := by
  classical
  choose W e hb t ht using h
  have hcover : U ≤ iSup W := by
    intro b hbu
    rw [Opens.mem_iSup]
    exact ⟨⟨b, hbu⟩, hb ⟨b, hbu⟩⟩
  have hcompat : ∀ i j, res _ (inf_le_left : W i ⊓ W j ≤ W i) (t i) =
      res _ (inf_le_right : W i ⊓ W j ≤ W j) (t j) := by
    intro i j
    apply constantValue_ext p J hp
    intro a ha
    rw [constantValue_res, constantValue_res]
    exact (ht i ⟨a, ha.1⟩).trans (ht j ⟨a, ha.2⟩).symm
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (constantImage p P 1) W U
    (fun i ↦ homOfLE (e i)) hcover t hcompat
  refine ⟨s, ?_, ?_⟩
  · intro b
    have hh := constantValue_res p J hp b.val (e b) (hb b) s
    have hsb : res _ (e b) s = t b := hs b
    rw [hsb] at hh
    exact hh.symm.trans (ht b ⟨b.val, hb b⟩)
  · intro t' ht'
    apply constantValue_ext p J hp
    intro b hb'
    exact (ht' ⟨b, hb'⟩).trans (by
      have hh := constantValue_res p J hp b (e ⟨b, hb'⟩) (hb ⟨b, hb'⟩) s
      have hsb : res _ (e ⟨b, hb'⟩) s = t ⟨b, hb'⟩ := hs ⟨b, hb'⟩
      rw [hsb] at hh
      exact (hh.symm.trans (ht ⟨b, hb'⟩ ⟨b, hb ⟨b, hb'⟩⟩)).symm)

end DirectImage

end ComplexGeometry
