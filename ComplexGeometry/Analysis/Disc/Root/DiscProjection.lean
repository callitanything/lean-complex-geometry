module

public import ComplexGeometry.Analysis.Hypersurface.Path.VanishingPaths
import ComplexGeometry.Analysis.Hypersurface.Path.DiscPaths
public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite projection of a hypersurface with auxiliary vanishing tests

Use the moments with constant weight to count distinct roots, and with
each auxiliary function as weight to count roots where it does not vanish.
-/

public noncomputable section

open Set Filter Metric
open scoped Topology unitInterval

namespace ComplexGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a b : E} {c w : ℂ} {r : ℝ} {d : ℕ}
  {F : E × ℂ → ℂ} {G : ι → E × ℂ → ℂ}

private def discWeight (G : ι → E × ℂ → ℂ) : Option ι → E × ℂ → ℂ
  | none => fun _ ↦ 1
  | some i => G i

/-- Vanishing tests in one fewer variable for a finite projection of
the equation `F = 0`. The integer `d` bounds the total multiplicity. -/
def discProjectionTests (F : E × ℂ → ℂ) (G : ι → E × ℂ → ℂ)
    (c : ℂ) (r : ℝ) (d : ℕ) (i : Option ι × Fin (d + 1)) (x : E) : ℂ :=
  discMomentDet (fun z ↦ F (x,z)) (fun z ↦ discWeight G i.1 (x,z)) c r i.2.val

private theorem analyticAt_discWeight (hG : ∀ i, AnalyticAt ℂ (G i) (a,w))
    (i : Option ι) : AnalyticAt ℂ (discWeight G i) (a,w) := by
  cases i with
  | none => exact analyticAt_const
  | some i => exact hG i

variable [FiniteDimensional ℂ E]

theorem analyticAt_discProjectionTests (hr : 0 < r)
    (hF : ∀ z ∈ sphere c r, AnalyticAt ℂ F (a,z)) (hn : ∀ z ∈ sphere c r, F (a,z) ≠ 0)
    (hG : ∀ i, ∀ z ∈ sphere c r, AnalyticAt ℂ (G i) (a,z)) (i : Option ι × Fin (d+1)) :
    AnalyticAt ℂ (discProjectionTests F G c r d i) a :=
  analyticAt_discMomentDet (G := discWeight G i.1) hr hF hn
    (fun z hz ↦ analyticAt_discWeight (fun j ↦ hG j z hz) i.1) i.2.val

theorem joinedPreservingZeros_of_discProjectionTests {U : Set E} {V : Set (E × ℂ)}
    (h : JoinedPreservingZeros (discProjectionTests F G c r d) U a b)
    (hdeg : ∀ x ∈ U, ∃ H : IsWeierstrassDisc (fun z ↦ F (x,z)) c r, H.degree ≤ d)
    (hF : ∀ x ∈ U, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (x,z))
    (hG : ∀ x ∈ U, ∀ z ∈ closedBall c r, ∀ i, AnalyticAt ℂ (G i) (x,z))
    (hV : U ×ˢ closedBall c r ⊆ V)
    (h₀ : F (a,c) = 0) (hu : ∀ z ∈ closedBall c r, F (a,z) = 0 → z = c)
    (hw : w ∈ closedBall c r) (h₁ : F (b,w) = 0) :
    JoinedPreservingZeros G V (a,c) (b,w) := by
  obtain ⟨γ, hγ, he⟩ := h
  choose H hd using fun t ↦ hdeg (γ t) (hγ t)
  have hA (t) := hF (γ t) (hγ t)
  have hB (i : Option ι) (t : I) :
      AnalyticOnNhd ℂ (fun z ↦ discWeight G i (γ t,z)) (closedBall c r) :=
    fun z hz ↦ (analyticAt_discWeight (hG _ (hγ t) z hz) i).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hcnt (i : Option ι) (t) (ht : t ≠ 0) :
      (H t).countNonzero (fun z ↦ discWeight G i (γ t,z)) =
        (H 1).countNonzero (fun z ↦ discWeight G i (γ 1,z)) := by
    refine (H t).countNonzero_eq_of_moments (H 1) (hB i t) (hB i 1) (hd t) (hd 1)
      (fun k hk ↦ ?_)
    rw [γ.target]
    exact he t ht (i, ⟨k, Nat.lt_succ_of_le hk⟩)
  have hc (t) (ht : t ≠ 0) : (H t).zeros.card = (H 1).zeros.card := by
    rw [← (H t).countNonzero_one, ← (H 1).countNonzero_one]
    exact hcnt none t ht
  have hs : c ∈ (H 0).zeros := (H 0).mem_zeros.mpr
    ⟨mem_closedBall_self (H 0).pos.le, by simpa using h₀⟩
  have huniq : ∀ z ∈ (H 0).zeros, z = c := by
    intro z hz
    obtain ⟨hz', he'⟩ := (H 0).mem_zeros.mp hz
    exact hu z hz' (by simpa using he')
  have ht : w ∈ (H 1).zeros := (H 1).mem_zeros.mpr ⟨hw, by simpa using h₁⟩
  obtain ⟨g,hg⟩ := IsWeierstrassDisc.exists_path H γ.continuous hA hs huniq ht hc
  refine ⟨γ.prod g, fun t ↦ hV ⟨hγ t, ((H t).mem_zeros.mp (hg t)).1⟩, fun t hne i ↦ ?_⟩
  have heq := IsWeierstrassDisc.zero_iff_on_path H γ.continuous hA hg (G := G i)
    (fun t z hz ↦ (hG _ (hγ t) z hz i).continuousAt) (hcnt (some i)) hne
  rw [γ.target] at heq
  exact heq

end ComplexGeometry
