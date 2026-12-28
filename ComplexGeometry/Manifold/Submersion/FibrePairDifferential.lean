module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Detecting a submersive pair by testing the second map on a fibre
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F X N B T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace T] [ChartedSpace ℂ T]

theorem surjective_mfderiv_pair_of_fibre {p : X → B} {f : X → T} {g : N → X} {b : B}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ g) (hc : ∀ z, p (g z) = b)
    (x : N) (hs : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (g x)))
    (hd : Surjective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ) (f ∘ g) x)) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun y ↦ (f y, p y)) (g x)) := by
  have hpa := (hp (g x)).mdifferentiableAt (by simp)
  have hfa := (hf (g x)).mdifferentiableAt (by simp)
  have hga := (hg x).mdifferentiableAt (by simp)
  have hconst : p ∘ g = fun _ ↦ b := funext hc
  have hpzero (v : F) :
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (g x) (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) g x v) = 0 := by
    have hcomp := mfderiv_comp x hpa hga
    rw [hconst, mfderiv_const] at hcomp
    have hv := congrArg (fun q : F →L[ℂ] ℂ ↦ q v) hcomp
    change (0 : F →L[ℂ] ℂ) v =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (g x)) ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) g x) v) at hv
    exact hv.symm
  have hfcomp := mfderiv_comp x hfa hga
  rw [mfderiv_prodMk hfa hpa]
  intro ⟨u, v⟩
  obtain ⟨w, hw⟩ := hs v
  change E at w
  let P : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (g x)
  let Q : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f (g x)
  let G : F →L[ℂ] E := mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) g x
  obtain ⟨t, ht⟩ := hd (u - Q w)
  change F at t
  have ht' : Q (G t) = u - Q w := by
    change (mfderiv 𝓘(ℂ, F) 𝓘(ℂ) (f ∘ g) x : F →L[ℂ] ℂ) = Q.comp G at hfcomp
    have hh := congrArg (fun l : F →L[ℂ] ℂ ↦ l t) hfcomp
    change (mfderiv 𝓘(ℂ, F) 𝓘(ℂ) (f ∘ g) x : F →L[ℂ] ℂ) t = Q (G t) at hh
    exact hh.symm.trans ht
  refine ⟨w + G t, ?_⟩
  change (Q (w + G t), P (w + G t)) = (u, v)
  apply Prod.ext
  · simp only [map_add, ht', add_sub_cancel]
  · change P w = v at hw
    have hpg : P (G t) = 0 := hpzero t
    simp only [map_add, hw, hpg, add_zero]

end ComplexGeometry
