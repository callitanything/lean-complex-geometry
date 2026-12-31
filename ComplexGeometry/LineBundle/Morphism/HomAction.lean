module

public import ComplexGeometry.LineBundle.Morphism.Basic

/-!
# Linear maps on sections induced by a line bundle morphism
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

namespace Hom

/-- Fiberwise identity, also for an atlas with varying preferred frames. -/
def identity (L : LineCocycle E M ι) : L.Hom L :=
  ⟨fun _ ↦ 1, by
    apply (L.mem_hom_iff_sectionsOn L).mpr
    intro U s
    simpa only [one_mul] using s.property
  ⟩

@[simp]
theorem identity_apply (L : LineCocycle E M ι) (x : M) :
    (identity L).val x = 1 := by
  rfl

/-- Composition of maps written in the order of function composition. -/
def comp (b : K.Hom N) (a : L.Hom K) : L.Hom N :=
  ⟨fun x ↦ b.val x * a.val x, by
    apply (L.mem_hom_iff_sectionsOn N).mpr
    intro U s
    have h := K.hom_mul_mem_on N b.property (⟨_, L.hom_mul_mem_on K a.property s⟩ : K.sectionsOn U)
    simpa only [mul_assoc] using h
  ⟩

@[simp]
theorem comp_apply (b : K.Hom N) (a : L.Hom K) (x : M) :
    (b.comp a).val x = b.val x * a.val x := by
  rfl

/-- Multiplication in preferred frames is linear over global holomorphic functions. -/
def mapSections (a : L.Hom K) : L.sections →ₗ[HolomorphicFunction E M] K.sections where
  toFun s := ⟨_, L.hom_mul_mem K a.property s.property⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    change a.val x * (s.val x + t.val x) = a.val x * s.val x + a.val x * t.val x
    ring
  map_smul' := by
    intro g s
    apply Subtype.ext
    funext x
    change a.val x * (g x * s.val x) = g x * (a.val x * s.val x)
    ring

@[simp]
theorem mapSections_apply (a : L.Hom K) (s : L.sections) (x : M) :
    (a.mapSections s).val x = a.val x * s.val x := by
  rfl

/-- The same multiplier in all fibers of the pullback. -/
def pullback (a : L.Hom K) {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f) :
    (L.pullback hf).Hom (K.pullback hf) :=
  ⟨a.val ∘ f, by
    exact ((L.homLine K).pullbackSections hf a).property
  ⟩

/-- The map over any open is linear over its own ring of holomorphic functions. -/
def mapOn (a : L.Hom K) (U : Opens M) :
    L.sectionsOn U →ₗ[HolomorphicFunction E U] K.sectionsOn U :=
  (a.pullback (contMDiff_subtypeVal (U := U))).mapSections

@[simp]
theorem mapOn_apply (a : L.Hom K) {U : Opens M} (s : L.sectionsOn U) (x : U) :
    (a.mapOn U s).val x = a.val x.val * s.val x := by
  rfl

theorem restrict_mapOn (a : L.Hom K) {U V : Opens M} (h : U ≤ V) (s : L.sectionsOn V) :
    K.restrictSections h (a.mapOn V s) = a.mapOn U (L.restrictSections h s) := by
  apply Subtype.ext
  rfl

theorem mapOn_comp (b : K.Hom N) (a : L.Hom K) (U : Opens M) (s : L.sectionsOn U) :
    (b.comp a).mapOn U s = b.mapOn U (a.mapOn U s) := by
  apply Subtype.ext
  funext x
  change (b.val x.val * a.val x.val) * s.val x = b.val x.val * (a.val x.val * s.val x)
  ring

theorem mapOn_identity (L : LineCocycle E M ι) (U : Opens M) (s : L.sectionsOn U) :
    (identity L).mapOn U s = s := by
  apply Subtype.ext
  funext x
  change 1 * s.val x = s.val x
  simp

end Hom

end ComplexGeometry.LineCocycle
