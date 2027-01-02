module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Equation.CartierEquations
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfaceEquation

/-!
# The line bundle of a closed smooth hypersurface

Local regular equations are unique up to a unit. Their ratios give
an effective Cartier divisor, with a canonical transverse section.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F E M : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {S : Set M} {x : M}

open LineCocycle

/-- Regular local equations define a transverse canonical section with the given zero set. -/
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

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E]

namespace IsSmoothHypersurface

variable (h : IsSmoothHypersurface F E S)

include h in
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
/-- A nonempty smooth hypersurface supplies a codimension-one model identification. -/
theorem nonempty_linearEquiv (hs : S.Nonempty) : Nonempty (E ≃ₗ[ℂ] F × ℂ) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨c, hcx, _⟩ := h.slice x hx
  exact ⟨(c.isLocalDiffeomorphAt _ _ _ hcx).mfderivToContinuousLinearEquiv (by simp) |>.toLinearEquiv⟩

include h in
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
    agree := fun i j x hi hj ↦ (hf i x hi).associated (hf j x hj) },hf⟩

/-- A choice of regular local equations, indexed by the ambient points. -/
@[expose] def cartier : CartierEquations E M M := (h.exists_cartierEquations).choose

theorem equation_regular {a : M} (hx : x ∈ (h.cartier).domain a) :
    IsRegularEquationAt E S ((h.cartier).equation a) x :=
  (h.exists_cartierEquations).choose_spec a x hx

/-- The divisor line of a smooth hypersurface. -/
@[expose] def line : LineCocycle E M M := (h.cartier).line

/-- The canonical section of the divisor line. -/
@[expose] def canonicalSection : (h.line).sections := (h.cartier).canonicalSection

/-- The canonical section vanishes precisely on the hypersurface and is transverse. -/
theorem isDefiningSection : IsDefiningSection (h.canonicalSection) S :=
  (h.cartier).isDefiningSection (h.exists_cartierEquations).choose_spec

/-- The zero set of the canonical section is the hypersurface. -/
theorem canonicalSection_zero_iff (x : M) : (h.canonicalSection).val x = 0 ↔ x ∈ S :=
  (h.isDefiningSection).zero_iff x

/-- Any other transverse defining section is identified by a unique line isomorphism. -/
theorem existsUnique_iso {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : IsDefiningSection s S) :
    ∃! d : (h.line).Iso L, d.sectionsEquiv (h.canonicalSection) = s :=
  (h.isDefiningSection).existsUnique_iso hs

/-- A transverse defining section determines the Picard class of the divisor line. -/
theorem picardClass_eq {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
    (hs : IsDefiningSection s S) : (h.line).picardClass = L.picardClass := by
  obtain ⟨d, _, _⟩ := h.existsUnique_iso hs
  exact (LineCocycle.picardClass_eq_iff _ _).mpr ⟨d⟩

end IsSmoothHypersurface

theorem isSmoothHypersurface_iff_exists_definingSection [FiniteDimensional ℂ F] (e : E ≃ₗ[ℂ] F × ℂ) :
    IsSmoothHypersurface F E S ↔
      ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s S := by
  refine ⟨fun h ↦ ⟨_,_,h.isDefiningSection⟩,?_⟩
  rintro ⟨L,s,hs⟩
  exact hs.isSmoothHypersurface e

omit [FiniteDimensional ℂ E] in
/-- Given the codimension-one relation between the finite-dimensional model spaces,
a closed smooth hypersurface is characterized by a transverse defining section. -/
theorem isSmoothHypersurface_iff_exists_definingSection_of_finrank [FiniteDimensional ℂ F]
    (d : Module.finrank ℂ E = Module.finrank ℂ F + 1) :
    IsSmoothHypersurface F E S ↔
      ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s S := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ (by simpa using d)
  let e : E ≃ₗ[ℂ] F × ℂ := LinearEquiv.ofFinrankEq E (F × ℂ) (by simpa [Module.finrank_prod] using d)
  exact isSmoothHypersurface_iff_exists_definingSection e

omit [FiniteDimensional ℂ E] in
/-- With the codimension-one relation between finite-dimensional models, a smooth
hypersurface is characterized by regular scalar equations near every point. -/
theorem isSmoothHypersurface_iff_local_equations_of_finrank [FiniteDimensional ℂ F]
    (d : Module.finrank ℂ E = Module.finrank ℂ F + 1) :
    IsSmoothHypersurface F E S ↔ ∀ x, ∃ f, IsRegularEquationAt E S f x := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ (by simpa using d)
  let e : E ≃ₗ[ℂ] F × ℂ := LinearEquiv.ofFinrankEq E (F × ℂ) (by simpa [Module.finrank_prod] using d)
  exact isSmoothHypersurface_iff_local_equations e

omit [FiniteDimensional ℂ E] in
/-- A closed holomorphic embedding with injective derivative is a smooth hypersurface
when the model finranks differ by one. At a source point, injectivity also implies that
the source model is finite-dimensional. -/
theorem isSmoothHypersurface_of_closedEmbedding_of_finrank
    {X : Type*} [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
    {i : X → M} (d : Module.finrank ℂ E = Module.finrank ℂ F + 1)
    (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hemb : Topology.IsClosedEmbedding i)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x)) :
    IsSmoothHypersurface F E (range i) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ (by simpa using d)
  refine ⟨hemb.isClosed_range, ?_⟩
  rintro _ ⟨x, rfl⟩
  let T : F →L[ℂ] E := mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x
  let : FiniteDimensional ℂ F := FiniteDimensional.of_injective T.toLinearMap (hinj x)
  let e : E ≃ₗ[ℂ] F × ℂ := LinearEquiv.ofFinrankEq E (F × ℂ) (by simpa [Module.finrank_prod] using d)
  exact (isSmoothHypersurface_of_closedEmbedding e hi hemb hinj).slice (i x) (mem_range_self x)

end ComplexGeometry
