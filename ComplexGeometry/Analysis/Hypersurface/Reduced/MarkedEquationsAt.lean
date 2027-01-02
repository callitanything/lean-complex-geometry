module

public import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedEquations
public import ComplexGeometry.Analysis.Hypersurface.Reduced.MarkedEquation
public import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts
import ComplexGeometry.Algebra.Polynomial.MarkedFactors

/-!
# Independence of the equations indexed by multiplicities

The two inputs may be changed by independent units on the overlap.
The factors may split and the two indexing sets may have different sizes.
-/

public section

open Filter SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E J K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype J] [Fintype K] {x : E} {f g f' g' : E → ℂ}
  {s : J → E → ℂ} {m a : J → ℕ} {s' : K → E → ℂ} {m' a' : K → ℕ}

theorem ReducedEquationsAt.associated_markedEquation [FiniteDimensional ℂ E]
    (h : ReducedEquationsAt f g s m a x) (h' : ReducedEquationsAt f' g' s' m' a' x)
    (hf : Associated (ofAnalyticAt f h.first) (ofAnalyticAt f' h'.first))
    (hg : Associated (ofAnalyticAt g h.second) (ofAnalyticAt g' h'.second)) (w : ℕ × ℕ) :
    Associated (ofAnalyticAt _ (analyticAt_markedEquation h.equations m a w))
      (ofAnalyticAt _ (analyticAt_markedEquation h'.equations m' a' w)) := by
  rw [germ_markedEquation, germ_markedEquation]
  exact h.factors.associated_markedProduct h'.factors hf hg w

theorem ReducedEquationsAt.associated_products (h : ReducedEquationsAt f g s m a x)
    {W : Finset (ℕ × ℕ)} (hw : ∀ i, (m i, a i) ∈ W) :
    let e := fun w : W ↦ markedEquation s m a w.val
    let he := fun w : W ↦ analyticAt_markedEquation h.equations m a w.val
    Associated (ofAnalyticAt _ (analyticAt_prod_pow (s := e) he (fun w ↦ w.val.1)))
      (ofAnalyticAt f h.first) ∧
    Associated (ofAnalyticAt _ (analyticAt_prod_pow (s := e) he (fun w ↦ w.val.2)))
      (ofAnalyticAt g h.second) := by
  classical
  dsimp only
  constructor
  · rw [prod_pow_germ (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val)
      (fun w ↦ w.val.1) (analyticAt_prod_pow
        (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val) (fun w ↦ w.val.1))]
    simp_rw [germ_markedEquation h.equations m a]
    rw [prod_markedProduct_pow _ hw Prod.fst]
    exact h.factors.first
  · rw [prod_pow_germ (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val)
      (fun w ↦ w.val.2) (analyticAt_prod_pow
        (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val) (fun w ↦ w.val.2))]
    simp_rw [germ_markedEquation h.equations m a]
    rw [prod_markedProduct_pow _ hw Prod.snd]
    exact h.factors.second

theorem ReducedEquationsAt.markedEquation_ne_zero (h : ReducedEquationsAt f g s m a x)
    (hf : f x ≠ 0) (w : ℕ × ℕ) : markedEquation s m a w x ≠ 0 := by
  classical
  have hfunit : IsUnit (ofAnalyticAt f h.first) :=
    (AnalyticGerm.isUnit_iff _).mpr (by simpa using hf)
  have hprod : IsUnit (∏ i, (ofAnalyticAt (s i) (h.equations i)) ^ m i) :=
    h.factors.first.isUnit_iff.mpr hfunit
  have hnonzero (i : J) : s i x ≠ 0 := by
    have hi : IsUnit (ofAnalyticAt (s i) (h.equations i)) := by
      apply isUnit_of_dvd_unit _ hprod
      exact dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (h.factors.positive i)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    simpa using (AnalyticGerm.isUnit_iff _).mp hi
  exact markedProduct_ne_zero w (fun i _ ↦ hnonzero i)

theorem ReducedEquationsAt.nonempty (h : ReducedEquationsAt f g s m a x)
    (hf : f x = 0) : Nonempty J := by
  classical
  by_contra hn
  let : IsEmpty J := not_nonempty_iff.mp hn
  have hu : IsUnit (ofAnalyticAt f h.first) := h.factors.first.isUnit_iff.mp (by simp)
  have hnz := (AnalyticGerm.isUnit_iff _).mp hu
  exact hnz (by simpa using hf)

end ComplexGeometry
