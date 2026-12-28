module

public import TauCeti.Analysis.Complex.Hartogs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Biholomorphisms of punctured complex vector spaces

The values of the two input maps at the punctures are immaterial. Hartogs extension and
density force the extended maps to be mutual inverses and to match the two missing points.
This applies, in particular, to lifts of maps of primary Hopf surfaces.
-/

public section

open Function Set

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
private theorem leftInverse_of_punctured [Nontrivial E] {p : E} {q : F}
    {f f' : E → F} {g g' : F → E}
    (hf : Continuous f') (hg : Continuous g') (hmap : MapsTo f {p}ᶜ {q}ᶜ)
    (hinv : LeftInvOn g f {p}ᶜ) (heq : EqOn f' f {p}ᶜ) (heq' : EqOn g' g {q}ᶜ) :
    LeftInverse g' f' := by
  have h : EqOn (g' ∘ f') id {p}ᶜ := by
    intro x hx
    exact (congrArg g' (heq hx)).trans ((heq' (hmap hx)).trans (hinv hx))
  exact fun x ↦ h.closure (hg.comp hf) continuous_id (dense_compl_singleton p x)

/-- A biholomorphism between complements of singletons extends uniquely to a
biholomorphism of the ambient spaces taking one missing point to the other. -/
theorem existsUnique_biholomorph_of_punctured [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hE : 2 ≤ Module.finrank ℂ E) (hF : 2 ≤ Module.finrank ℂ F)
    {p : E} {q : F} {f : E → F} {g : F → E}
    (hf : DifferentiableOn ℂ f {p}ᶜ) (hg : DifferentiableOn ℂ g {q}ᶜ)
    (hmf : MapsTo f {p}ᶜ {q}ᶜ) (hmg : MapsTo g {q}ᶜ {p}ᶜ)
    (hinv : InvOn g f {p}ᶜ {q}ᶜ) :
    ∃! e : E ≃ F, Differentiable ℂ e ∧ Differentiable ℂ e.symm ∧
      e p = q ∧ EqOn e f {p}ᶜ ∧ EqOn e.symm g {q}ᶜ := by
  have := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hE)
  have := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hF)
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨u, hu, huf⟩ := TauCeti.exists_differentiable_eqOn_compl_singleton hE p hf
  obtain ⟨v, hv, hvg⟩ := TauCeti.exists_differentiable_eqOn_compl_singleton hF q hg
  have hvu := leftInverse_of_punctured hu.continuous hv.continuous hmf hinv.1 huf hvg
  have huv := leftInverse_of_punctured hv.continuous hu.continuous hmg hinv.2 hvg huf
  have hp : u p = q := by
    by_contra h
    have hx : u p ∈ {q}ᶜ := mem_compl_singleton_iff.mpr h
    exact mem_compl_singleton_iff.mp (hmg hx) ((hvg hx).symm.trans (hvu p))
  refine ⟨⟨u, v, hvu, huv⟩, ⟨hu, hv, hp, huf, hvg⟩, ?_⟩
  rintro e ⟨he, _, _, hef, _⟩
  exact Equiv.ext fun x ↦ (hef.trans huf.symm).closure he.continuous hu.continuous
    (dense_compl_singleton p x)

end ComplexGeometry
