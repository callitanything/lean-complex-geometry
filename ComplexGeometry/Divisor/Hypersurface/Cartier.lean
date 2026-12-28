module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Equation.CartierEquations

/-!
# The line bundle of a closed smooth hypersurface

Local regular equations are unique up to a unit. Their ratios give
an effective Cartier divisor, with a canonical transverse section.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F E M : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {S : Set M} {x : M}

open LineCocycle

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem CartierEquations.isDefiningSection {ι : Type*} (D : CartierEquations E M ι)
    (h : ∀ i x, x ∈ D.domain i → IsRegularEquationAt E S (D.equation i) x) :
    IsDefiningSection D.canonicalSection S := by
  refine ⟨fun x ↦ (h _ x (D.mem_domain x)).zero_iff,?_⟩
  intro x hx
  let i := D.indexAt x
  have hi := h i x (D.mem_domain x)
  have he : D.line.coeff D.canonicalSection.val i =ᶠ[𝓝 x] D.equation i := by
    filter_upwards [(D.domain i).isOpen.mem_nhds (D.mem_domain x)] with y hy
    exact D.coeff_canonicalSection hy
  have hd := ((hi.regular.mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq_abuse
    he).mfderiv
  change Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (D.line.coeff D.canonicalSection.val i) x)
  rw [hd]
  exact hi.surjective hx

namespace IsSmoothHypersurface

variable (h : IsSmoothHypersurface F E S) (e : E ≃ₗ[ℂ] F × ℂ)

include h e in
theorem exists_cartierEquations : ∃ D : CartierEquations E M M,
    ∀ i x, x ∈ D.domain i → IsRegularEquationAt E S (D.equation i) x := by
  choose U f hx hf using h.exists_regular_equation
  exact ⟨{
    domain := U
    indexAt := id
    mem_domain := hx
    equation := f
    regular := fun i x hi ↦ (hf i x hi).regular
    nonzero := fun i x hi ↦ (hf i x hi).frequently_ne_zero
    agree := fun i j x hi hj ↦ (hf i x hi).associated e (hf j x hj) },hf⟩

/-- A choice of regular local equations, indexed by the ambient points. -/
def cartier : CartierEquations E M M := (h.exists_cartierEquations e).choose

theorem equation_regular {a : M} (hx : x ∈ (h.cartier e).domain a) :
    IsRegularEquationAt E S ((h.cartier e).equation a) x :=
  (h.exists_cartierEquations e).choose_spec a x hx

/-- The divisor line of a smooth hypersurface. -/
def line : LineCocycle E M M := (h.cartier e).line

/-- The canonical section of the divisor line. -/
def canonicalSection : (h.line e).sections := (h.cartier e).canonicalSection

theorem isDefiningSection : IsDefiningSection (h.canonicalSection e) S :=
  (h.cartier e).isDefiningSection (h.exists_cartierEquations e).choose_spec

theorem canonicalSection_zero_iff (x : M) : (h.canonicalSection e).val x = 0 ↔ x ∈ S :=
  (h.isDefiningSection e).zero_iff x

theorem existsUnique_iso {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : IsDefiningSection s S) :
    ∃! d : (h.line e).Iso L, d.sectionsEquiv (h.canonicalSection e) = s :=
  (h.isDefiningSection e).existsUnique_iso e hs

end IsSmoothHypersurface

theorem isSmoothHypersurface_iff_exists_definingSection (e : E ≃ₗ[ℂ] F × ℂ) :
    IsSmoothHypersurface F E S ↔
      ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s S := by
  refine ⟨fun h ↦ ⟨_,_,h.isDefiningSection e⟩,?_⟩
  rintro ⟨L,s,hs⟩
  exact hs.isSmoothHypersurface e

end ComplexGeometry
