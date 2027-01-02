module

public import ComplexGeometry.Manifold.Product.ComplexProductModel
import ComplexGeometry.Manifold.Product.ProductCharts
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Torus.TranslationProjection

/-!
# Holomorphic addition on a complex torus
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

theorem contMDiff_torus_add :
    ContMDiff 𝓘(ℂ, E × E) 𝓘(ℂ, E) ∞
      (fun z : AddAction.orbitRel.Quotient L E × AddAction.orbitRel.Quotient L E ↦
        z.1 + z.2) := by
  let : ChartedSpace (E × E) (E × E) := chartedSpaceSelf (E × E)
  let q := translationProjection L
  have hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q :=
    isLocalDiffeomorph_translationProjection L
  have hprod : IsLocalDiffeomorph 𝓘(ℂ, E × E) 𝓘(ℂ, E × E) ∞ (Prod.map q q) := by
    simpa only [← modelWithCornersSelf_prod] using isLocalDiffeomorph_prod_domain hq hq
  have hsur : Surjective (Prod.map q q) := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := (show Surjective q from Quotient.mk_surjective) a
    obtain ⟨y, rfl⟩ := (show Surjective q from Quotient.mk_surjective) b
    exact ⟨(x, y), rfl⟩
  apply contMDiff_of_surjective_chart hprod hsur
  have he : (fun z : AddAction.orbitRel.Quotient L E × AddAction.orbitRel.Quotient L E ↦
      z.1 + z.2) ∘ Prod.map q q = q ∘ (fun z : E × E ↦ z.1 + z.2) := by
    funext z
    exact (Submodule.orbitRelQuotient_mk_add L z.1 z.2).symm
  rw [he]
  exact hq.contMDiff.comp (contDiff_fst.add contDiff_snd).contMDiff

end ComplexGeometry
