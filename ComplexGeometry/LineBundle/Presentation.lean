module

public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Changing presentations and indexing a line bundle by points

The preferred atlas at all points already covers the base. Using this
atlas keeps the group of isomorphism classes in the universe of the
base, independently of the original indexing type.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- A common formula for preferred-frame transitions gives an isomorphism
acting as the identity on stored scalars. Only germs along the diagonal
are compared. -/
def isoOfFactorEq (L : LineCocycle E M ι) (K : LineCocycle E M κ)
    (h : ∀ x, ∀ᶠ y in 𝓝 x,
      L.factor (L.indexAt y) (L.indexAt x) y =
        K.factor (K.indexAt y) (K.indexAt x) y) :
    L.Iso K where
  hom := ⟨fun _ ↦ 1, by
    apply (L.mem_hom_iff_at_index K).mpr
    intro x
    apply (contMDiffAt_const : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun _ : M ↦ (1 : ℂ)) x).congr_of_eventuallyEq
    filter_upwards [h x, (L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y he hy
    have hn := L.factor_ne_zero (L.mem_domain y) hy
    simp only [LineCocycle.coeff, mul_one]
    rw [← he]
    exact div_self hn
  ⟩
  ne_zero _ := one_ne_zero

/-- Use at each point its entire preferred frame neighbourhood. -/
def centered (L : LineCocycle E M ι) : LineCocycle E M M where
  domain x := L.domain (L.indexAt x)
  indexAt x := x
  mem_domain := L.mem_domain
  factor x y := L.factor (L.indexAt x) (L.indexAt y)
  regular x y := L.regular (L.indexAt x) (L.indexAt y)
  self x := L.self (L.indexAt x)
  comp x y z := L.comp (L.indexAt x) (L.indexAt y) (L.indexAt z)

/-- Reindexing by points preserves the line. -/
def centeredIso (L : LineCocycle E M ι) : L.centered.Iso L :=
  L.centered.isoOfFactorEq L (by
    intro x
    exact Filter.Eventually.of_forall (fun y ↦ rfl)
  )

@[simp]
theorem centeredIso_apply (L : LineCocycle E M ι) (x : M) :
    L.centeredIso.hom.val x = 1 := by
  rfl

theorem centered_sections (L : LineCocycle E M ι) :
    L.centered.sections = L.sections := by
  ext s
  rw [L.centered.mem_sections_iff_at_index, L.mem_sections_iff_at_index]
  rfl

theorem centered_centered (L : LineCocycle E M ι) :
    L.centered.centered = L.centered := by
  rfl

end ComplexGeometry.LineCocycle
