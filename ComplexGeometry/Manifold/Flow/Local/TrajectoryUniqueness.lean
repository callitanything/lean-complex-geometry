module

public import ComplexGeometry.Manifold.Flow.Local.TrajectoryAt
public import Mathlib.Analysis.Calculus.MeanValue
import ComplexGeometry.Manifold.Embedding.SliceCoordinates

/-!
# Uniqueness on a connected time domain
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {V : X → E} {γ η : ℂ → X} {z : ℂ}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem eventuallyEq_trajectory {φ : X → F} {v : F}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ φ (γ z))
    (hv : ∀ᶠ x in 𝓝 (γ z), modelDifferential E F φ x (V x) = v)
    (hγ : ∀ᶠ t in 𝓝 z, IsTrajectoryAt V γ t)
    (hη : ∀ᶠ t in 𝓝 z, IsTrajectoryAt V η t) (he : γ z = η z) :
    γ =ᶠ[𝓝 z] η := by
  have h : ∀ᶠ x in 𝓝 (γ z), x ∈ hφ.localInverse.target ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ φ x ∧ modelDifferential E F φ x (V x) = v :=
    Eventually.and (hφ.localInverse.open_target.mem_nhds hφ.localInverse_mem_target)
      ((eventually_isLocalDiffeomorphAt hφ).and hv)
  have aux (f : ℂ → X) (hf : ∀ᶠ t in 𝓝 z, IsTrajectoryAt V f t) (hfz : γ z = f z) :
      ∀ᶠ t in 𝓝 z, f t ∈ hφ.localInverse.target ∧ HasDerivAt (φ ∘ f) v t := by
    have hc : Tendsto f (𝓝 z) (𝓝 (γ z)) := hfz.symm ▸ hf.self_of_nhds.holomorphic.continuousAt
    filter_upwards [hf,hc.eventually h] with t ht hx
    exact ⟨hx.1,hx.2.2 ▸ (isTrajectoryAt_iff_coordinate_deriv hx.2.1 ht.holomorphic).mp ht⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((aux γ hγ rfl).and (aux η hη he))
  have hEq : EqOn (φ ∘ γ) (φ ∘ η) (ball z r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected
      (fun t ht ↦ (hb ht).1.2.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hb ht).2.2.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hb ht).1.2.deriv.trans (hb ht).2.2.deriv.symm)
      (mem_ball_self hr) (congrArg φ he)
  filter_upwards [ball_mem_nhds z hr] with t ht
  exact (hφ.localInverse_left_inv (hb ht).1.1).symm.trans
    ((congrArg hφ.localInverse (hEq ht)).trans (hφ.localInverse_left_inv (hb ht).2.1))

theorem eqOn_trajectory [T2Space X] {S : Set ℂ} (ho : IsOpen S) (hc : IsPreconnected S)
    (hγ : ∀ t ∈ S, IsTrajectoryAt V γ t) (hη : ∀ t ∈ S, IsTrajectoryAt V η t)
    (hv : ∀ t ∈ S, ∃ (φ : X → F) (v : F),
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ φ (γ t) ∧
      ∀ᶠ x in 𝓝 (γ t), modelDifferential E F φ x (V x) = v)
    (hz : z ∈ S) (he : γ z = η z) : EqOn γ η S := by
  let U := {t ∈ S | γ t = η t}
  let W := {t ∈ S | γ t ≠ η t}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht,het⟩
    obtain ⟨φ,v,hφ,hv⟩ := hv t ht
    have hn := ho.eventually_mem ht
    exact hn.and (eventuallyEq_trajectory hφ hv (hn.mono hγ) (hn.mono hη) het)
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨ht,het⟩
    exact (ho.eventually_mem ht).and (((hγ t ht).holomorphic.continuousAt.prodMk_nhds
      (hη t ht).holomorphic.continuousAt).eventually
        (isClosed_diagonal.isOpen_compl.eventually_mem
          (show (γ t,η t) ∈ (diagonal X)ᶜ from het)))
  have hsub := hc.subset_left_of_subset_union hu hw
    (disjoint_left.mpr fun _ h k ↦ k.2 h.2)
    (fun t ht ↦ (em (γ t = η t)).imp (And.intro ht) (And.intro ht))
    ⟨z,hz,hz,he⟩
  exact fun _ ht ↦ (hsub ht).2

end ComplexGeometry
