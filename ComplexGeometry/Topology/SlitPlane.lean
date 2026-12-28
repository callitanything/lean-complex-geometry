module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# A plane with a closed collection of parallel half-lines removed
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

/-- Delete the downward vertical rays from the points of $A$ on the horizontal axis. -/
def upperSlit (A : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∉ A ∨ 0 < p.2}

theorem isOpen_upperSlit {A : Set ℝ} (h : IsClosed A) : IsOpen (upperSlit A) := by
  change IsOpen ((Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Set.Ioi (0 : ℝ)))
  exact (h.isOpen_compl.preimage continuous_fst).union (isOpen_Ioi.preimage continuous_snd)

private def slitRoot (d y : ℝ) : ℝ := (y + Real.sqrt (y ^ 2 + 4 * d)) / 2

private theorem slitRoot_pos {d y : ℝ} (hd : 0 ≤ d) (hp : 0 < d ∨ 0 < y) :
    0 < slitRoot d y := by
  have hs := Real.sqrt_nonneg (y ^ 2 + 4 * d)
  have hs2 : (Real.sqrt (y ^ 2 + 4 * d)) ^ 2 = y ^ 2 + 4 * d :=
    Real.sq_sqrt (by positivity)
  dsimp [slitRoot]
  rcases hp with hp | hp <;> nlinarith [sq_nonneg (Real.sqrt (y ^ 2 + 4 * d) + y)]

private theorem slitRoot_equation {d y : ℝ} (hd : 0 ≤ d) :
    (slitRoot d y) ^ 2 - y * slitRoot d y = d := by
  have hs2 : (Real.sqrt (y ^ 2 + 4 * d)) ^ 2 = y ^ 2 + 4 * d :=
    Real.sq_sqrt (by positivity)
  dsimp [slitRoot]
  nlinarith

private theorem slitRoot_inv {d y : ℝ} (hd : 0 ≤ d) (hp : 0 < d ∨ 0 < y) :
    slitRoot d y - d / slitRoot d y = y := by
  have hp' := slitRoot_pos hd hp
  have he := slitRoot_equation (y := y) hd
  field_simp
  nlinarith

private theorem slitRoot_forward {d t : ℝ} (hd : 0 ≤ d) :
    slitRoot d (Real.exp t - d / Real.exp t) = Real.exp t := by
  let u := Real.exp t
  let y := u - d / u
  have hu : 0 < u := Real.exp_pos t
  have hy : 0 < d ∨ 0 < y := by
    by_cases hd0 : d = 0
    · right
      simpa [y, hd0] using hu
    · exact Or.inl (lt_of_le_of_ne hd (Ne.symm hd0))
  have hp := slitRoot_pos hd hy
  have he := slitRoot_equation (y := y) hd
  have hpoly : u ^ 2 - y * u = d := by
    dsimp [y]
    field_simp
    ring
  have hyu : y ≤ u := sub_le_self u (div_nonneg hd hu.le)
  have hsum : 0 < slitRoot d y + u - y := by linarith
  have heq : (slitRoot d y - u) * (slitRoot d y + u - y) = 0 := by nlinarith [he, hpoly]
  have hh : slitRoot d y = u := by
    rcases mul_eq_zero.mp heq with hh | hh
    · linarith
    · linarith
  exact hh

/-- The slit plane is a plane, even for infinitely many rays if their feet form
a closed set. -/
theorem exists_homeomorph_upperSlit {A : Set ℝ} (h : IsClosed A) :
    Nonempty (↥(upperSlit A) ≃ₜ ℝ × ℝ) := by
  by_cases hA : A.Nonempty
  · let d : ℝ → ℝ := fun x ↦ Metric.infDist x A
    have hd (x : ℝ) : 0 ≤ d x := Metric.infDist_nonneg
    have hdpos {x : ℝ} (hx : x ∉ A) : 0 < d x := (h.notMem_iff_infDist_pos hA).mp hx
    have hdn (x : ↥(upperSlit A)) : 0 < d x.val.1 ∨ 0 < x.val.2 := by
      rcases x.property with hx | hx
      · exact Or.inl (hdpos hx)
      · exact Or.inr hx
    let q : ↥(upperSlit A) → ℝ := fun p ↦ slitRoot (d p.val.1) p.val.2
    have hq (p : ↥(upperSlit A)) : 0 < q p := slitRoot_pos (hd _) (hdn p)
    let forward : ℝ × ℝ → ↥(upperSlit A) := fun p ↦
      ⟨(p.1, Real.exp p.2 - d p.1 / Real.exp p.2), by
        by_cases hp : p.1 ∈ A
        · right
          have hz : d p.1 = 0 := Metric.infDist_zero_of_mem hp
          simpa [hz] using Real.exp_pos p.2
        · exact Or.inl hp⟩
    let backward : ↥(upperSlit A) → ℝ × ℝ := fun p ↦ (p.val.1, Real.log (q p))
    have hdcont : Continuous d := Metric.continuous_infDist_pt A
    have hqc : Continuous q := by
      dsimp [q, slitRoot]
      fun_prop
    have hfc : Continuous forward := by
      apply Continuous.subtype_mk
      change Continuous (fun p : ℝ × ℝ ↦ (p.1, Real.exp p.2 - d p.1 / Real.exp p.2))
      have hexp : Continuous (fun p : ℝ × ℝ ↦ Real.exp p.2) := Real.continuous_exp.comp continuous_snd
      exact continuous_fst.prodMk (hexp.sub ((hdcont.comp continuous_fst).div hexp
        (fun p ↦ ne_of_gt (Real.exp_pos p.2))))
    have hbc : Continuous backward := by
      dsimp [backward]
      apply Continuous.prodMk (continuous_fst.comp continuous_subtypeVal)
      exact continuous_iff_continuousAt.mpr (fun p ↦ (Real.continuousAt_log (ne_of_gt (hq p))).comp hqc.continuousAt)
    refine ⟨{
      toFun := backward
      invFun := forward
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hbc
      continuous_invFun := hfc }⟩
    · intro p
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change Real.exp (Real.log (q p)) - d p.val.1 / Real.exp (Real.log (q p)) = p.val.2
        rw [Real.exp_log (hq p)]
        exact slitRoot_inv (hd _) (hdn p)
    · rintro ⟨x,t⟩
      apply Prod.ext
      · rfl
      · change Real.log (slitRoot (d x) (Real.exp t - d x / Real.exp t)) = t
        rw [slitRoot_forward (hd x), Real.log_exp]
  · have hAe : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst A
    have hu : upperSlit (∅ : Set ℝ) = univ := by ext p; simp [upperSlit]
    exact ⟨(Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)⟩

end ComplexGeometry
