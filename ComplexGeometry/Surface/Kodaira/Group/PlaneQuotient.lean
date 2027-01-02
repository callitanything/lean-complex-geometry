module

public import ComplexGeometry.Surface.Kodaira.Presentation
import ComplexGeometry.Topology.GroupAction.Proper.FiberDisplacement
import ComplexGeometry.Manifold.Quotient.QuotientModels
public import ComplexGeometry.Manifold.Quotient.FreeQuotient
public import Mathlib.RingTheory.Finiteness.Prod
import ComplexGeometry.Surface.EllipticBundle.Torus

/-!
# Compact quotients by the affine period group
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.KodairaData

variable (d : KodairaData)

instance instProperlyDiscontinuousSMulShift : ProperlyDiscontinuousSMul d.Shift (ℂ × ℂ) := by
  let a := fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ p.2.1 - p.1.1
  let b := fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ p.2.2 - p.1.2 - d.c * star (a p) * p.1.1
  refine properlyDiscontinuousSMul_of_fiber_displacement d.base d.fiber Shift.u Shift.v d.q
    Shift.mem (fun _ _ ↦ Shift.ext) a b (by unfold a; fun_prop)
    (by unfold b a; fun_prop) ?_ ?_
  · intro g x
    simp [a, smul_apply]
  intro g x
  simp [a, b, smul_apply]

abbrev Surface := MulAction.orbitRel.Quotient d.Shift (ℂ × ℂ)

abbrev proj : ℂ × ℂ → d.Surface := orbitProjection d.Shift

theorem presentation : d.IsPresentation (ℂ × ℂ) d.proj :=
  ⟨isLocalDiffeomorph_orbitProjection d.Shift, Quotient.mk_surjective,
    fun _ _ ↦ orbitProjection_eq_iff _⟩

theorem surface : IsCompactComplexSurface (ℂ × ℂ) d.Surface :=
  d.presentation.bundle.surface (by simp [finrank_prod])

theorem primary_iff : IsPrimaryKodairaSurface (ℂ × ℂ) d.Surface ↔ d.c ≠ 0 :=
  d.presentation.primary_iff d.surface.dimension

theorem torus_iff : IsComplexTorus (ℂ × ℂ) d.Surface ↔ d.c = 0 :=
  d.presentation.torus_iff d.surface.dimension

variable {d} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] {p : ℂ × ℂ → Y}

theorem IsPresentation.exists_diffeomorph (h : d.IsPresentation E p) :
    ∃ e : d.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, E)⟯ Y, e ∘ d.proj = p :=
  exists_diffeomorph_of_same_fibers_models d.presentation.localDiffeomorph
    d.presentation.surjective h.localDiffeomorph h.surjective
    (fun x y ↦ (d.presentation.orbits x y).trans (h.orbits x y).symm)

theorem presentation_of_diffeomorph (e : d.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, E)⟯ Y) :
    d.IsPresentation E (e ∘ d.proj) :=
  ⟨fun x ↦ (d.presentation.localDiffeomorph x).comp _ _ (e.isLocalDiffeomorph _),
    e.surjective.comp d.presentation.surjective,
    fun x y ↦ e.injective.eq_iff.trans (d.presentation.orbits x y)⟩

end ComplexGeometry.KodairaData
