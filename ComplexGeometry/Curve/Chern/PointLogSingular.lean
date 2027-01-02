module

public import ComplexGeometry.Curve.Chern.PointLogClass
public import ComplexGeometry.Topology.Cohomology.Cech.CechCochainDescent
public import ComplexGeometry.Topology.Winding.Cochain
public import ComplexGeometry.Curve.Chern.PointLogCover
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# A singular representative for the exponential class of a point

On the centered chart the representing cocycle is the coboundary of
the winding increment. It vanishes on every simplex missing the point.
This statement concerns integral cochains before evaluation on homology.
-/

public section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.CurveDivisor

open scoped ContDiff Manifold
open Singular

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B] [ParacompactSpace B]

theorem PointLogCover.firstChern_eq_ordinaryClass {b : B} (c : PointLogCover b)
    (z : SC (G := ℤ) (singularSet B) 2)
    (hD : ∀ s : (singularSet B) _⦋2⦌, (∀ y, s.down.hom y ∈ c.U b) →
      z.val s = Integral.SimplicialCochains.differential (singularSet B) ℤ 1
        (Winding.cochain (curveParameter b)) s)
    (hV : ∀ s : (singularSet B) _⦋2⦌, (∀ y, s.down.hom y ≠ b) → z.val s = 0) :
    (line (point b)).firstChern = ordinaryClass (TopCat.of B) ℤ 2 z := by
  obtain ⟨q, hq, htwo, hclass⟩ := c.firstChern_log
  rw [hclass]
  let a : B → (singularSet B) _⦋1⦌ → ℤ := fun i s ↦
    if i = b then -Winding.cochain (curveParameter b) s else 0
  apply toSingular_eq_of_values c.iSup_eq_top q hq z a c.sheetDifference htwo
  · intro i j s hi hj
    by_cases hib : i = b
    · subst i
      by_cases hjb : j = b
      · subst j
        simp [a, PointLogCover.sheetDifference, PointLogCover.branchIndex]
      · have h := Winding.cochain_eq (curveParameter b) (D := (c.U b : Set B) ∩ c.U j) (g := c.branch j)
          ((c.continuousOn j).mono Set.inter_subset_right)
          (fun x hx ↦ c.exp j hjb x hx.1 hx.2) (fun x ↦ ⟨hi x, hj x⟩)
        simp [a, PointLogCover.sheetDifference, PointLogCover.branchIndex, hjb] at ⊢
        exact h
    · by_cases hjb : j = b
      · subst j
        have h := Winding.cochain_eq (curveParameter b) (D := (c.U b : Set B) ∩ c.U i) (g := c.branch i)
          ((c.continuousOn i).mono Set.inter_subset_right)
          (fun x hx ↦ c.exp i hib x hx.1 hx.2) (fun x ↦ ⟨hj x, hi x⟩)
        simp [a, PointLogCover.sheetDifference, PointLogCover.branchIndex, hib] at ⊢
        omega
      · simp [a, PointLogCover.sheetDifference, hib, hjb]
  · intro i s hi
    by_cases hib : i = b
    · subst i
      have ha : a b = -(Winding.cochain (curveParameter b)) := by
        funext t
        simp [a]
      rw [ha, map_neg, Pi.neg_apply, hD s hi]
    · have hs : ∀ y, s.down.hom y ≠ b := fun y ↦ c.ne_center hib (hi y)
      have hz := hV s hs
      have ha : a i = 0 := by funext t; simp [a, hib]
      rw [ha, map_zero, Pi.zero_apply, hz, neg_zero]

theorem exists_point_cocycle (b : B) {D : Set B} (hD : IsOpen D) (hb : b ∈ D)
    (hs : D ⊆ (chartAt ℂ b).source) :
    ∃ z : SC (G := ℤ) (singularSet B) 2,
      (line (point b)).firstChern = ordinaryClass (TopCat.of B) ℤ 2 z ∧
      (∀ s : (singularSet B) _⦋2⦌, (∀ y, s.down.hom y ∈ D) →
        z.val s = Integral.SimplicialCochains.differential (singularSet B) ℤ 1
          (Winding.cochain (curveParameter b)) s) ∧
      (∀ s : (singularSet B) _⦋2⦌, (∀ y, s.down.hom y ≠ b) → z.val s = 0) := by
  have hV : IsOpen ({b}ᶜ : Set B) := isClosed_singleton.isOpen_compl
  have hu : D ∪ {b}ᶜ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases h : x = b
    · subst x; exact Or.inl hb
    · exact Or.inr h
  have hp : ContinuousOn (curveParameter b) D :=
    (contMDiffOn_curveParameter b).continuousOn.mono hs
  have hn : ∀ x ∈ D ∩ {b}ᶜ, curveParameter b x ≠ 0 := by
    intro x hx
    exact (curveParameter_eq_zero_iff (hs hx.1)).not.mpr hx.2
  obtain ⟨z, hzD, hzV⟩ := Winding.exists_cocycle (curveParameter b) hD hV hu hp hn
  obtain ⟨c, hc⟩ := PointLogCover.exists_le b (hD.mem_nhds hb)
  refine ⟨z, ?_, hzD, ?_⟩
  · apply c.firstChern_eq_ordinaryClass z
    · intro s h
      exact hzD s (fun y ↦ hc (h y))
    · intro s h
      exact hzV s h
  · intro s h
    exact hzV s h

end ComplexGeometry.CurveDivisor
