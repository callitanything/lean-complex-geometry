module

public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Pullback of a holomorphic line bundle

Composition of local coefficients works for holomorphic maps of arbitrary
relative dimension and for restrictions. No derivative determinant enters
the pullback of an arbitrary line bundle.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)
  {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : N → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

/-- Pull back the atlas, including its preferred frame at each point. -/
def pullback : LineCocycle F N ι where
  domain i := Opens.comap ⟨f, hf.continuous⟩ (L.domain i)
  indexAt := L.indexAt ∘ f
  mem_domain x := L.mem_domain (f x)
  factor i j := L.factor i j ∘ f
  regular := by
    intro i j
    exact (L.regular i j).comp hf.contMDiffOn (fun _ hx ↦ hx)
  self i x hx := L.self i (f x) hx
  comp i j k x hi hj hk := L.comp i j k (f x) hi hj hk

@[simp]
theorem pullback_coeff_comp (s : M → ℂ) (i : ι) (x : N) :
    (L.pullback hf).coeff (s ∘ f) i x = L.coeff s i (f x) := by
  rfl

theorem pullback_mem {s : M → ℂ} (hs : s ∈ L.sections) :
    s ∘ f ∈ (L.pullback hf).sections := by
  intro i
  exact ((L.mem_sections_iff).mp hs i).comp hf.contMDiffOn (fun _ hx ↦ hx)

/-- The pullback on global sections. -/
def pullbackSections : L.sections →ₗ[ℂ] (L.pullback hf).sections where
  toFun s := ⟨s.val ∘ f, L.pullback_mem hf s.property⟩
  map_add' := by
    intro a b
    rfl
  map_smul' := by
    intro a b
    rfl

/-- Pullback of a global section is composition with the holomorphic map in the pulled-back frames. -/
@[simp]
theorem pullbackSections_apply (s : L.sections) (x : N) :
    (L.pullbackSections hf s).val x = s.val (f x) := by
  rfl

theorem pullbackSections_injective (hs : Surjective f) : Injective (L.pullbackSections hf) := by
  intro a b hab
  apply Subtype.ext
  funext x
  obtain ⟨y, rfl⟩ := hs x
  exact congr_fun (congrArg Subtype.val hab) y

@[simp]
theorem pullback_id : L.pullback (contMDiff_id (I := 𝓘(ℂ, E)) (M := M)) = L := by
  cases L
  rfl

theorem pullback_comp {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace P] [ChartedSpace G P] {g : P → N}
    (hg : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ g) :
    (L.pullback hf).pullback hg = L.pullback (hf.comp hg) := by
  cases L
  rfl

end ComplexGeometry.LineCocycle
