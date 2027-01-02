module

public import ComplexGeometry.Surface.Inoue.Map.Straighten
import ComplexGeometry.Manifold.Quotient.QuotientModels
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The quotient family over the complex parameter line
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.InouePlus

variable (P : InouePlus)

instance continuous_family : ContinuousConstSMul P.FamilyGroup (InouePlane × ℂ) :=
  ⟨fun g ↦ (P.holomorphic g).continuous⟩

theorem quotient : IsQuotientCoveringMap P.proj P.FamilyGroup :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem proj_local : IsLocalDiffeomorph (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ))
    𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ P.proj := by
  rw [← modelWithCornersSelf_prod]
  exact isLocalDiffeomorph_orbitProjection P.FamilyGroup

theorem manifold : IsManifold 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ P.Total := inferInstance

theorem connected : ConnectedSpace P.Total :=
  P.quotient.surjective.connectedSpace P.quotient.continuous

def parameter (x : P.Total) : ℂ := (P.trivialization x).2

theorem parameter_proj (z : InouePlane × ℂ) : P.parameter (P.proj z) = z.2 := by
  rw [parameter, P.trivialization_proj]

theorem parameter_comp : P.parameter ∘ P.proj = Prod.snd := funext P.parameter_proj

theorem parameter_proper : IsProperMap P.parameter :=
  isProperMap_snd_of_compactSpace.comp P.trivialization.isProperMap

theorem parameter_surjective : Surjective P.parameter :=
  fun u ↦ ⟨P.proj (InouePlane.base, u), P.parameter_proj _⟩

theorem parameter_holomorphic : ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ, ℂ) ∞ P.parameter := by
  apply contMDiff_of_surjective_chart P.proj_local P.quotient.surjective
  rw [P.parameter_comp]
  exact contMDiff_snd

theorem exists_section (x : P.Total) : ∃ s : ℂ → P.Total,
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ s ∧ P.parameter ∘ s = id ∧
      s (P.parameter x) = x := by
  obtain ⟨⟨y, u⟩, rfl⟩ := P.quotient.surjective x
  refine ⟨fun v ↦ P.proj (y, v), P.proj_local.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    funext (fun _ ↦ P.parameter_proj _), ?_⟩
  rw [P.parameter_proj]

end ComplexGeometry.InouePlus
