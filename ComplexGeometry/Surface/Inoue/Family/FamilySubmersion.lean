module

import ComplexGeometry.Manifold.Product.ProductSubmersion
public import ComplexGeometry.Surface.Inoue.Family.FamilyFiber
public import ComplexGeometry.Surface.Inoue.Basic
public import Mathlib.Geometry.Manifold.Submersion

/-!
# The positive Inoue family is a proper holomorphic submersion
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.InouePlus

variable (P : InouePlus)

theorem parameter_submersion :
    Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ P.parameter :=
  isSubmersion_of_product_cover P.proj_local P.quotient.surjective P.parameter_comp

theorem parameter_surjective_mfderiv (x : P.Total) :
    Surjective (mfderiv 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) P.parameter x) := by
  obtain ⟨s, hs, he, hx⟩ := P.exists_section x
  have h (u : ℂ) :
      Surjective (mfderiv 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) P.parameter (s u)) := by
    have hd := mfderiv_comp u (P.parameter_holomorphic.mdifferentiable (by simp) (s u))
      (hs.mdifferentiable (by simp) u)
    rw [he, mfderiv_id] at hd
    intro v
    exact ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) s u v,
      DFunLike.congr_fun hd.symm v⟩
  rw [← hx]
  exact h _

theorem proper_family :
    IsProperMap P.parameter ∧ Surjective P.parameter ∧
      ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ P.parameter ∧
      Manifold.IsSubmersion 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ P.parameter ∧
      ∀ u : ℂ, IsInoueSurface (ℂ × ℂ) (P.atParam u).Surface ∧
        Topology.IsClosedEmbedding (P.inclusion u) ∧
        ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (P.inclusion u) ∧
        range (P.inclusion u) = P.parameter ⁻¹' {u} ∧
        ∀ x : (P.atParam u).Surface, ∃ r : P.Total → (P.atParam u).Surface,
          ContMDiffAt 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ r (P.inclusion u x) ∧
          r ∘ P.inclusion u =ᶠ[𝓝 x] id :=
  ⟨P.parameter_proper, P.parameter_surjective, P.parameter_holomorphic, P.parameter_submersion,
    fun u ↦ ⟨(P.atParam u).isInoueSurface, P.closedEmbedding u, P.inclusion_holomorphic u,
      P.range_inclusion u, P.local_retraction u⟩⟩

end ComplexGeometry.InouePlus
