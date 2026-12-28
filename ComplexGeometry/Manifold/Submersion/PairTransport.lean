module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import ComplexGeometry.Manifold.Open.OpenRestriction
public import Mathlib.Analysis.Complex.Basic

/-!
# Transport of a submersive pair under a local biholomorphic base change
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X Y B T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace T] [ChartedSpace ℂ T]

theorem surjective_mfderiv_pair_of_localDiffeomorph
    {p : X → B} {f : X → T} {g : Y → X} {s : Y → ℂ} {a : B → ℂ} {b : ℂ → ℂ} {r : Y}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hs : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ s)
    (hg : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g r)
    (ha : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ a (p (g r)))
    (hb : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ b (s r))
    (he : ∀ y, a (p (g y)) = b (s y))
    (hd : Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun x ↦ (f x, p x)) (g r))) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ)) (fun y ↦ (f (g y), s y)) r) := by
  have hpa := (hp (g r)).mdifferentiableAt (by simp)
  have hfa := (hf (g r)).mdifferentiableAt (by simp)
  have hsa := (hs r).mdifferentiableAt (by simp)
  have hga := hg.mdifferentiableAt (by simp)
  have haa := ha.mdifferentiableAt (by simp)
  have hba := hb.mdifferentiableAt (by simp)
  let P : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (g r)
  let F : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f (g r)
  let G : E ≃L[ℂ] E := hg.mfderivToContinuousLinearEquiv (by simp)
  let A : ℂ ≃L[ℂ] ℂ := ha.mfderivToContinuousLinearEquiv (by simp)
  let B' : ℂ ≃L[ℂ] ℂ := hb.mfderivToContinuousLinearEquiv (by simp)
  let S : E →L[ℂ] ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) s r
  have hfg := mfderiv_comp r hfa hga
  have hpg := mfderiv_comp r hpa hga
  have hag := mfderiv_comp r haa (hpa.comp r hga)
  have hbs := mfderiv_comp r hba hsa
  have hefun : a ∘ (p ∘ g) = b ∘ s := funext he
  rw [hefun, hbs, hpg] at hag
  have hlinear : A.toContinuousLinearMap.comp (P.comp G.toContinuousLinearMap) =
      B'.toContinuousLinearMap.comp S := hag.symm
  rw [mfderiv_prodMk hfa hpa] at hd
  have hd' : Surjective (F.prod P) := hd
  have hfg' : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (f ∘ g) r : E →L[ℂ] ℂ) = F.comp G.toContinuousLinearMap := hfg
  change Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ))
    (fun y ↦ ((f ∘ g) y, s y)) r)
  rw [mfderiv_prodMk (hfa.comp r hga) hsa]
  intro ⟨u, v⟩
  obtain ⟨w, hw⟩ := hd' (u, A.symm (B' v))
  have hw1 : F w = u := congrArg Prod.fst hw
  have hw2 : P w = A.symm (B' v) := congrArg Prod.snd hw
  refine ⟨G.symm w, ?_⟩
  change (((mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (f ∘ g) r : E →L[ℂ] ℂ) (G.symm w)),
    S (G.symm w)) = (u, v)
  apply Prod.ext
  · rw [hfg']
    change F (G (G.symm w)) = u
    rw [G.apply_symm_apply]
    exact hw1
  · apply B'.injective
    have hh := congrArg (fun k : E →L[ℂ] ℂ ↦ k (G.symm w)) hlinear
    change A (P (G (G.symm w))) = B' (S (G.symm w)) at hh
    rw [G.apply_symm_apply, hw2, A.apply_symm_apply] at hh
    exact hh.symm

end ComplexGeometry
