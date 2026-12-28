module

public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Singular cocycles with prescribed values on small simplices

Extend a cohomology class from the simplicial subset of small simplices,
then extend a primitive of the discrepancy as a function on simplices.
This preserves the prescribed values on the nose.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] {ι : Type} {G : Type} [AddCommGroup G]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem exists_extension_of_small_cocycle (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ x, ∃ i, x ∈ U i) (n : ℕ)
    (z : SC (G := G) (SmallSingular.cover X U : SSet) (n+1)) :
    ∃ c : SC (G := G) (singularSet X) (n+1), restrict (SmallSingular.cover X U).ι (n+1) c = z := by
  let K := SmallSingular.cover X U
  let e := Integral.SmallSingular.ordinaryOpenCoverEquiv X U ho hu G (n + 1)
  obtain ⟨a, ha⟩ := ordinary_rep (X := TopCat.of X) (G := G) (m := n + 1)
    (e.symm (scClass G K (n + 1) z))
  have hclass : scClass G K (n + 1) (restrict K.ι (n + 1) a) = scClass G K (n + 1) z := by
    have h := congrArg e ha
    rw [LinearEquiv.apply_symm_apply] at h
    change Integral.SmallSingular.ordinaryOpenCoverEquiv X U ho hu G (n + 1)
      (ordinaryClass (TopCat.of X) G (n + 1) a) = _ at h
    simpa only [Integral.SmallSingular.ordinaryOpenCoverEquiv_apply,
      Integral.SmallSingular.ordinaryRestriction, ordinaryClass, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, pull_class] using h
  have hd : restrict K.ι (n + 1) a - z ∈
      Integral.NonnegativeCohomology.boundaries (Integral.SimplicialCochains.differential K G)
        (Integral.SimplicialCochains.differential_square K G) (n + 1) := by
    apply (Submodule.Quotient.eq _).mp
    exact hclass
  obtain ⟨b, hb⟩ := hd
  let j : (K : SSet) _⦋n⦌ → (singularSet X) _⦋n⦌ := K.ι.app _
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext h
  let b' : Integral.SimplicialCochains.Cochain (singularSet X) G n :=
    Function.extend j b (fun _ ↦ 0)
  have hb' : Integral.SimplicialCochains.pullback G K.ι n b' = b := by
    funext x
    exact hj.extend_apply b (fun _ ↦ 0) x
  let d := Integral.NonnegativeCohomology.boundary
    (Integral.SimplicialCochains.differential (singularSet X) G)
    (Integral.SimplicialCochains.differential_square (singularSet X) G) n b'
  refine ⟨a - d, ?_⟩
  apply Subtype.ext
  change Integral.SimplicialCochains.pullback G K.ι (n + 1) (a.val - d.val) = z.val
  rw [map_sub]
  change Integral.SimplicialCochains.pullback G K.ι (n + 1) a.val -
    Integral.SimplicialCochains.pullback G K.ι (n + 1)
      (Integral.SimplicialCochains.differential (singularSet X) G n b') = z.val
  rw [Integral.SimplicialCochains.pullback_differential, hb']
  have hh := congrArg Subtype.val hb
  change Integral.SimplicialCochains.differential K G n b =
    Integral.SimplicialCochains.pullback G K.ι (n + 1) a.val - z.val at hh
  rw [hh]
  abel

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem exists_local_cocycle {D V : Set X} (hD : IsOpen D) (hV : IsOpen V)
    (hu : D ∪ V = Set.univ) (n : ℕ) (w : Integral.SimplicialCochains.Cochain (singularSet X) G n)
    (hw : ∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ D ∩ V) →
      Integral.SimplicialCochains.differential (singularSet X) G n w s = 0) :
    ∃ c : SC (G := G) (singularSet X) (n+1),
      (∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ D) →
        c.val s = Integral.SimplicialCochains.differential (singularSet X) G n w s) ∧
      (∀ s : (singularSet X) _⦋n+1⦌, (∀ y, s.down.hom y ∈ V) → c.val s = 0) := by
  let U : Bool → Set X := fun i ↦ if i then V else D
  have ho (i : Bool) : IsOpen (U i) := by cases i <;> simp [U, hD, hV]
  have hcov (x : X) : ∃ i, x ∈ U i := by
    have hx : x ∈ D ∪ V := by rw [hu]; trivial
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let K := SmallSingular.cover X U
  let δw := Integral.SimplicialCochains.differential (singularSet X) G n w
  let q : Integral.SimplicialCochains.Cochain K G (n + 1) := fun s ↦
    if (K.ι.app _ s) ∈ (SmallSingular.inSubset X D).obj _ then δw (K.ι.app _ s) else 0
  have qD (s : K.toSSet _⦋n+1⦌) (h : K.ι.app _ s ∈ (SmallSingular.inSubset X D).obj _) :
      q s = δw (K.ι.app _ s) := by
    change s.val ∈ (SmallSingular.inSubset X D).obj _ at h
    change (if s.val ∈ (SmallSingular.inSubset X D).obj _ then δw s.val else 0) = δw s.val
    rw [ite_eq_left h]
  have qV (s : K.toSSet _⦋n+1⦌) (h : K.ι.app _ s ∈ (SmallSingular.inSubset X V).obj _) :
      q s = 0 := by
    by_cases hD' : K.ι.app _ s ∈ (SmallSingular.inSubset X D).obj _
    · rw [qD s hD']
      apply hw
      intro y
      exact ⟨(SmallSingular.mem_inSubset_iff X D _ _).mp hD' y,
        (SmallSingular.mem_inSubset_iff X V _ _).mp h y⟩
    · change s.val ∉ (SmallSingular.inSubset X D).obj _ at hD'
      change (if s.val ∈ (SmallSingular.inSubset X D).obj _ then δw s.val else 0) = 0
      rw [ite_eq_right hD']
  have qclosed : Integral.SimplicialCochains.differential K G (n + 1) q = 0 := by
    funext τ
    have hτ : K.ι.app _ τ ∈ (SmallSingular.cover X U).obj _ := τ.property
    obtain ⟨i, hi⟩ := (SmallSingular.mem_cover_iff X U _ _).mp hτ
    cases i with
    | false =>
      have hτD : K.ι.app _ τ ∈ (SmallSingular.inSubset X D).obj _ :=
        (SmallSingular.mem_inSubset_iff X D _ _).mpr hi
      have hfaces (j : Fin (n + 3)) : K.ι.app _ (K.toSSet.δ j τ) ∈
          (SmallSingular.inSubset X D).obj _ := by
        exact (SmallSingular.inSubset X D).map (SimplexCategory.δ j).op hτD
      have hsq := congrFun (Integral.SimplicialCochains.differential_square (singularSet X) G n w) (K.ι.app _ τ)
      rw [Integral.SimplicialCochains.differential_apply] at hsq ⊢
      simp only [Pi.zero_apply] at hsq ⊢
      calc
        _ = ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val • δw ((singularSet X).δ j (K.ι.app _ τ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [qD _ (hfaces j)]
          rfl
        _ = 0 := hsq
    | true =>
      have hτV : K.ι.app _ τ ∈ (SmallSingular.inSubset X V).obj _ :=
        (SmallSingular.mem_inSubset_iff X V _ _).mpr hi
      have hfaces (j : Fin (n + 3)) : K.ι.app _ (K.toSSet.δ j τ) ∈
          (SmallSingular.inSubset X V).obj _ := by
        exact (SmallSingular.inSubset X V).map (SimplexCategory.δ j).op hτV
      rw [Integral.SimplicialCochains.differential_apply]
      simp only [Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j hj
      rw [qV _ (hfaces j), smul_zero]
  let z : SC (G := G) K (n + 1) := ⟨q, qclosed⟩
  obtain ⟨c, hc⟩ := exists_extension_of_small_cocycle U ho hcov n z
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    let t : K.toSSet _⦋n+1⦌ := ⟨s, (SmallSingular.mem_cover_iff X U _ s).mpr ⟨false, hs⟩⟩
    have ht := congrArg (fun q : SC (G := G) K (n + 1) ↦ q.val t) hc
    exact ht.trans (qD t ((SmallSingular.mem_inSubset_iff X D _ s).mpr hs))
  · intro s hs
    let t : K.toSSet _⦋n+1⦌ := ⟨s, (SmallSingular.mem_cover_iff X U _ s).mpr ⟨true, hs⟩⟩
    have ht := congrArg (fun q : SC (G := G) K (n + 1) ↦ q.val t) hc
    exact ht.trans (qV t ((SmallSingular.mem_inSubset_iff X V _ s).mpr hs))

end ComplexGeometry.Singular
