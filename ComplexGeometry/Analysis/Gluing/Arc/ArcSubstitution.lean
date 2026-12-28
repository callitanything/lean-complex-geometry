module

public import ComplexGeometry.Analysis.Gluing.Majorant.GeometricMajorant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Substitution of a formal arc in a multilinear series

The coefficient in each positive degree is a linear term plus a sum
that only uses coefficients in strictly smaller degrees.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Turn Taylor coefficients of one variable into a formal series. -/
def arc (a : ℕ → V) : FormalMultilinearSeries ℂ ℂ V :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

@[simp] theorem arc_coeff (a : ℕ → V) (n : ℕ) : (arc a).coeff n = a n := by
  rw [FormalMultilinearSeries.coeff,arc,ContinuousMultilinearMap.mkPiRing_apply]
  simp

@[simp] theorem arc_norm (a : ℕ → V) (n : ℕ) : ‖arc a n‖ = ‖a n‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a n)

@[simp] theorem arc_of_coeff (p : FormalMultilinearSeries ℂ ℂ V) : arc p.coeff = p :=
  funext p.mkPiRing_coeff_eq

variable (q : FormalMultilinearSeries ℂ V W) (a : ℕ → V)

/-- Coefficients obtained by substitution. The constant term of the inner series is ignored. -/
def substArc : ℕ → W := (q.comp (arc a)).coeff

theorem substArc_comp (p : FormalMultilinearSeries ℂ W Y) :
    substArc p (substArc q a) = substArc (p.comp q) a := by
  rw [substArc, substArc, arc_of_coeff, substArc, FormalMultilinearSeries.comp_assoc]

theorem arc_applyComposition {n : ℕ} (c : Composition n) :
    (arc a).applyComposition c 1 = fun i ↦ a (c.blocksFun i) := by
  funext i
  exact arc_coeff a (c.blocksFun i)

theorem substArc_eq (n : ℕ) :
    substArc q a n = ∑ c : Composition n, q c.length (fun i ↦ a (c.blocksFun i)) := by
  rw [substArc, FormalMultilinearSeries.coeff, FormalMultilinearSeries.comp,
    _root_.sum_apply]
  exact sum_congr rfl fun c _ ↦ by rw [FormalMultilinearSeries.compAlongComposition_apply,
    arc_applyComposition]

def remainder (n : ℕ) : W :=
  ∑ c ∈ higher n, q c.length (fun i ↦ a (c.blocksFun i))

theorem remainder_congr {a b : ℕ → V} {n : ℕ} (h : ∀ k, 0 < k → k < n → a k = b k) :
    remainder q a n = remainder q b n := by
  refine sum_congr rfl fun c hc ↦ congrArg (q c.length) (funext fun i ↦ ?_)
  exact h _ (c.one_le_blocksFun i) (block_lt hc i)

theorem substArc_succ {n : ℕ} (hn : 0 < n) :
    substArc q a n = q 1 (fun _ ↦ a n) + remainder q a n := by
  have he : (univ : Finset (Composition n)) = insert (Composition.single n hn) (higher n) := by
    ext c
    simp only [mem_univ,mem_insert,Composition.eq_single_iff_length hn,mem_higher,true_iff]
    have := c.length_pos_of_pos hn
    omega
  rw [substArc_eq,he,sum_insert (by simp [mem_higher]),remainder]
  refine congrArg (· + _) (q.congr (Composition.single_length hn) ?_)
  intros
  rw [Composition.single_blocksFun hn]

end ComplexGeometry.SeriesMajorant
