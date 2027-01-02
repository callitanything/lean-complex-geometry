module

import ComplexGeometry.Topology.PointReplacement.PointTransport
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Order.ProjIcc
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart

/-!
# Lifting a homotopy with compact parameter space through local products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} (h : HasLocalProducts p)

include h

/-- The lift stays fixed on every parameter where the base path stays fixed. -/
theorem HasLocalProducts.exists_lift_compact_homotopy
    {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (H : C(I × K, B)) (f : C(K, X)) (hf : ∀ x, p (f x) = H (0, x)) :
    ∃ G : C(I × K, X), (∀ y, p (G y) = H y) ∧ (∀ x, G (0, x) = f x) ∧
      ∀ x, (∀ t, H (t, x) = H (0, x)) → ∀ t, G (t, x) = f x := by
  classical
  choose V hVo hVc hVt using h
  let R : B → (Unit → X) → Prop := fun b e ↦ p (e ()) = b
  let transports (b : B) : FiberTransport R (V b) :=
    ((Classical.choice (hVt b)).nonempty_pointTransport (hVo b)).some
  let clamp : ℝ → I := Set.projIcc 0 1 (by norm_num)
  let H' : ℝ → I × K → B := fun s y ↦ H (clamp s * y.1, y.2)
  have hH : Continuous (uncurry H') := by
    dsimp [H', clamp]
    fun_prop
  have hH0 (y : I × K) : H' 0 y = H (0, y.2) := by simp [H', clamp]
  have hH1 (y : I × K) : H' 1 y = H y := by simp [H', clamp]
  let A : Set (I × K) := {y | y.1 = 0 ∨ ∀ t, H (t, y.2) = H (0, y.2)}
  have hA : ∀ y ∈ A, ∀ s, H' s y = H' 0 y := by
    intro y hy s
    rcases hy with hy | hy
    · simp [H', hy]
    · rw [hH0]
      exact hy (clamp s * y.1)
  let init : I × K → Unit → X := fun y _ ↦ f y.2
  have hinit : Continuous (uncurry init) := by
    change Continuous (fun y : (I × K) × Unit ↦ f y.1.2)
    fun_prop
  have hinitR : ∀ y, R (H' 0 y) (init y) := by
    intro y
    change p (f y.2) = H' 0 y
    rw [hH0]
    exact hf y.2
  obtain ⟨g, hg, hgr, hfixed⟩ := exists_transport_along_homotopy
    (K := (univ : Set (I × K))) (A := A) isCompact_univ hVo
    (fun c ↦ ⟨c, hVc c⟩) transports hH (by simp) hA hinit hinitR
  let G : C(I × K, X) := ⟨fun y ↦ g y (), by
    have hh : Continuous (fun y : I × K ↦ (y, ())) := continuous_id.prodMk continuous_const
    exact hg.comp hh⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro y
    change p (g y ()) = H y
    have hh := hgr y
    change p (g y ()) = H' 1 y at hh
    simpa only [hH1] using hh
  · intro x
    have hh := congrFun (hfixed (show (0, x) ∈ A from Or.inl rfl)) ()
    exact hh
  · intro x hx t
    have hh := congrFun (hfixed (show (t, x) ∈ A from Or.inr hx)) ()
    exact hh

end ComplexGeometry
