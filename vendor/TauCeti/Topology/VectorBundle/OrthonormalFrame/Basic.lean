/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Topology/VectorBundle/OrthonormalFrame/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Topology.VectorBundle.GramSchmidt
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Topology.Maps.Proper.Basic
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# The orthonormal frame bundle of a Riemannian or Hermitian vector bundle

Let `𝕜` be `ℝ` or `ℂ` (an `RCLike` field), let `E → B` be a vector bundle over `𝕜` with model fibre
`F` whose fibres carry inner products with continuous norm (`TauCeti.ContinuousFiberNorm`; for
`𝕜 = ℝ` this holds for continuous Riemannian bundles), and let `V` be an inner product space over
`𝕜`. An orthonormal frame of the fibre `E b` modelled on `V` is a linear isometric equivalence
`V ≃ₗᵢ[𝕜] E b`; when `V` is `EuclideanSpace 𝕜 (Fin n)` this is an ordered orthonormal basis of
`E b`. The orthonormal frame bundle `TauCeti.OrthonormalFrameBundle 𝕜 F E V` is the set of pairs
of a base point and an orthonormal frame of the fibre over it. It carries the topology of
pointwise convergence of frames in the total space of `E`: a map into it is continuous exactly
when, for every `v : V`, the image of `v` under the frame is a continuous map into the total space
(`TauCeti.OrthonormalFrameBundle.continuous_iff`). For `𝕜 = ℝ` this is the orthonormal frame
bundle of a Riemannian vector bundle, with structure group the orthogonal group `O(n)`; for
`𝕜 = ℂ` it is the unitary frame bundle of a Hermitian vector bundle, with structure group the
unitary group `U(n)`.

The unitary group of `V`, as the group `unitary (V →L[𝕜] V)` of unitary elements of the operator
algebra with its operator-norm topology, acts on the right by precomposition. When `V` is
finite-dimensional the action is continuous, and on each fibre it is free
(`TauCeti.OrthonormalFrameBundle.smul_eq_self_iff`) and transitive
(`TauCeti.OrthonormalFrameBundle.exists_smul_eq_iff`).

A linear trivialization `e` of `E`, a model basis `c` of `F` and an orthonormal basis `b` of `V`
with a common finite index type give a local orthonormal frame over `e.baseSet`
(`Bundle.Trivialization.orthonormalFrame`): Gram–Schmidt applied to the inverse images of `c`,
matched with `b`. It is a continuous local section of the frame bundle
(`Bundle.Trivialization.continuous_orthonormalFrame`). Dividing by it trivializes the frame bundle
over `e.baseSet` with fibre the unitary group (`Bundle.Trivialization.orthonormalFrameBundle`),
and this trivialization is equivariant for the right action
(`Bundle.Trivialization.orthonormalFrameBundle_smul`). So when `V` has the dimension of `F`, the
orthonormal frame bundle is locally trivial with structure group the unitary group of `V`, by
trivializations equivariant for the action
(`TauCeti.OrthonormalFrameBundle.exists_trivialization`).

The frame bundle recovers `E` as its associated bundle with fibre the standard representation of
the unitary group on `V`. Two pairs of a frame and a vector give the same point `p v` of the
total space exactly when they have the form `(p, g w)` and `(p • g, w)`
(`TauCeti.OrthonormalFrameBundle.totalSpaceMk_frame_apply_eq_iff`), and applying frames to vectors
is an open map (`TauCeti.OrthonormalFrameBundle.isOpenMap_totalSpaceMk_frame_apply`): local frames
through a given frame provide continuous local sections. So when `V` has the dimension of `F`, the
quotient of `OrthonormalFrameBundle 𝕜 F E V × V` by this relation is homeomorphic to the total
space of `E` (`TauCeti.OrthonormalFrameBundle.associatedHomeomorph`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle 𝕜 F E V`: the orthonormal frames of the fibres of `E` modelled
  on `V`, with the right action of `unitary (V →L[𝕜] V)`.
* `TauCeti.OrthonormalFrameBundle.coord`: a frame read in a linear trivialization, as a linear map
  `V →L[𝕜] F`; over the base set of the trivialization these form a continuous family
  (`TauCeti.OrthonormalFrameBundle.continuousOn_coord`).
* `Bundle.Trivialization.orthonormalFrame`: the Gram–Schmidt orthonormal frame over the base set
  of a linear trivialization.
* `Bundle.Trivialization.orthonormalFrameAt`: that frame extended to every point of the base;
  reading vectors in it is continuous over the base set
  (`Bundle.Trivialization.continuousOn_orthonormalFrameAt_symm`), and so is applying it to a fixed
  vector (`Bundle.Trivialization.continuousOn_totalSpaceMk_orthonormalFrameAt`).
* `Bundle.Trivialization.orthonormalFrameBundle`: the induced trivialization of the frame bundle.
* `TauCeti.OrthonormalFrameBundle.frameDivision`: the unitary transformation `φ⁻¹ ∘ ψ` carrying a
  frame `φ` to a frame `ψ` of the same fibre; it depends continuously on continuous families of
  frames (`TauCeti.OrthonormalFrameBundle.continuousOn_frameDivision`).
* `TauCeti.OrthonormalFrameBundle.associatedRel`: the relation `(p, g w) ∼ (p • g, w)` on pairs of
  a frame and a vector, whose quotient is the associated bundle with fibre `V`.
* `TauCeti.OrthonormalFrameBundle.associatedHomeomorph`: the homeomorphism from that associated
  bundle onto the total space of `E`.

## Main results

* `TauCeti.OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply`: applying frames to vectors
  is jointly continuous.
* `TauCeti.OrthonormalFrameBundle.continuousOn_frame_symm_apply`,
  `TauCeti.OrthonormalFrameBundle.continuous_frame_symm_apply`: vectors read in frames,
  `y ↦ (f y).frame.symm (w y)`, depend continuously on the frames and the vectors; in particular a
  continuous section read in the frames, `p ↦ p.frame.symm (σ p.proj)`, is continuous.
* `Bundle.Trivialization.continuous_orthonormalFrame`,
  `Bundle.Trivialization.continuous_orthonormalFrame_symm_apply`: the local orthonormal frame is a
  continuous local section, and reading vectors in it is continuous.
* `TauCeti.continuous_totalSpaceMk_apply_of_orthonormalFrame`: a family of operators on the fibres
  acts continuously on the total space when it is continuous read in the local orthonormal frames.
* `TauCeti.OrthonormalFrameBundle.smul_eq_self_iff`,
  `TauCeti.OrthonormalFrameBundle.exists_smul_eq_iff`: the action is free and transitive on fibres.
* `TauCeti.OrthonormalFrameBundle.exists_trivialization`: the frame bundle is locally trivial,
  equivariantly for the action.
* `TauCeti.OrthonormalFrameBundle.isProperMap_proj`: for a finite-dimensional frame domain,
  the projection of the frame bundle is proper,
  so the frames over a compact set of the base form a compact set.
* `TauCeti.OrthonormalFrameBundle.exists_subseq_tendsto`: over a first-countable base with
  finite-dimensional model fibre, frames over converging base points have a convergent subsequence
  over the limiting point.
* `TauCeti.OrthonormalFrameBundle.isOpenQuotientMap_totalSpaceMk_frame_apply`: applying frames to
  vectors is an open quotient map onto the total space of `E`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (Euclidean vector bundles and orthonormal frames by Gram–Schmidt).
* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 4 (principal bundles and their associated fibre bundles) and Chapter 5, §§4–5
  (the principal bundle of orthonormal frames).
* Properness of the projection without a model-fibre dimension hypothesis
  (`TauCeti.OrthonormalFrameBundle.isProperMap_proj`) draws on
  [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

open Bundle Set InnerProductSpace MulOpposite
open scoped Topology

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} {F : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

namespace TauCeti

/-- The orthonormal frame bundle of the vector bundle `E` with model fibre `F` and fibre inner
products over `𝕜`,
modelled on the inner product space `V`: the pairs of a point of the base and a linear isometric
equivalence from `V` to the fibre over it. The model fibre `F` enters only through the topology,
which is read in the total space of `E`. -/
structure OrthonormalFrameBundle (𝕜 : Type*) [RCLike 𝕜] (F : Type*) (E : B → Type*)
    [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace 𝕜 (E x)] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] where
  /-- The base point. -/
  proj : B
  /-- The orthonormal frame of the fibre over the base point. -/
  frame : V ≃ₗᵢ[𝕜] E proj

namespace OrthonormalFrameBundle

section Action

variable [CompleteSpace V]

end Action

variable [TopologicalSpace (TotalSpace F E)]

/-- The topology of pointwise convergence of frames: the coarsest topology for which applying
the frames to each vector of `V` is continuous into the total space of `E`. -/
instance : TopologicalSpace (OrthonormalFrameBundle 𝕜 F E V) :=
  .induced (fun p v ↦ (⟨p.proj, p.frame v⟩ : TotalSpace F E)) Pi.topologicalSpace

/-- A map into the orthonormal frame bundle is continuous exactly when its frames, applied to each
vector of `V`, give continuous maps into the total space of `E`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → OrthonormalFrameBundle 𝕜 F E V} :
    Continuous f ↔ ∀ v, Continuous fun x ↦ (⟨(f x).proj, (f x).frame v⟩ : TotalSpace F E) :=
  continuous_induced_rng.trans continuous_pi_iff

variable [NormedAddCommGroup F] [TopologicalSpace B] [FiberBundle F E]

variable [NormedSpace 𝕜 F] [VectorBundle 𝕜 F E]

end OrthonormalFrameBundle

end TauCeti

open TauCeti OrthonormalFrameBundle

namespace Bundle.Trivialization

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (c : Module.Basis ι 𝕜 F) (b : OrthonormalBasis ι 𝕜 V)

/-- The local orthonormal frame over the base set of a linear trivialization `e`: the
Gram–Schmidt orthonormal basis `e.orthonormalBasis c` of each fibre, matched with the orthonormal
basis `b` of `V`. -/
def orthonormalFrame (y : e.baseSet) : V ≃ₗᵢ[𝕜] E y :=
  b.equiv (e.orthonormalBasis c y) (Equiv.refl ι)

omit [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] in
/-- The local orthonormal frame sends `v` to the combination of the Gram–Schmidt basis vectors
with the coordinates of `v` in `b`. -/
theorem orthonormalFrame_apply (y : e.baseSet) (v : V) :
    e.orthonormalFrame c b y v = ∑ i, ⟪b i, v⟫_𝕜 • e.orthonormalBasis c y i := by
  simp [orthonormalFrame, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_apply_apply]

omit [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] in
/-- The inverse of the local orthonormal frame reads a vector of the fibre through its coordinates
in the Gram–Schmidt basis. -/
theorem orthonormalFrame_symm_apply (y : e.baseSet) (x : E y) :
    (e.orthonormalFrame c b y).symm x = ∑ i, ⟪e.orthonormalBasis c y i, x⟫_𝕜 • b i := by
  simp [orthonormalFrame, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_apply_apply]

/-- The local orthonormal frame is a continuous local section of the orthonormal frame bundle. -/
theorem continuous_orthonormalFrame :
    Continuous fun y : e.baseSet ↦
      (⟨y, e.orthonormalFrame c b y⟩ : OrthonormalFrameBundle 𝕜 F E V) := by
  refine OrthonormalFrameBundle.continuous_iff.2 fun v ↦ ?_
  have hT (i : ι) : Continuous fun y : e.baseSet ↦ (e ⟨y, e.orthonormalBasis c y i⟩).2 :=
    continuous_snd.comp (e.continuousOn.comp_continuous (e.continuous_orthonormalBasis c i)
      fun y ↦ e.mem_source.2 y.property)
  have hc : Continuous fun y : e.baseSet ↦
      ∑ i, ⟪b i, v⟫_𝕜 • (e ⟨y, e.orthonormalBasis c y i⟩).2 :=
    continuous_finsetSum Finset.univ fun i _ ↦ (hT i).const_smul _
  refine (e.continuousOn_symm.comp_continuous (continuous_subtypeVal.prodMk hc)
    fun y ↦ ⟨y.property, mem_univ _⟩).congr fun y ↦ ?_
  -- In the coordinates of `e`, the frame applied to `v` is the matching combination of the
  -- coordinates of the Gram–Schmidt basis vectors.
  have hsum : ∑ i, ⟪b i, v⟫_𝕜 • (e ⟨y, e.orthonormalBasis c y i⟩).2 =
      (e ⟨y, e.orthonormalFrame c b y v⟩).2 := by
    simp only [← e.continuousLinearMapAt_apply_of_mem (R := 𝕜) y.property, orthonormalFrame_apply,
      map_sum, map_smul]
  simp [hsum, e.symm_apply_apply_mk y.property]

/-- Reading a vector of the total space over the base set of `e` in the local orthonormal frame is
continuous. -/
theorem continuous_orthonormalFrame_symm_apply :
    Continuous fun x : (TotalSpace.proj ⁻¹' e.baseSet : Set (TotalSpace F E)) ↦
      (e.orthonormalFrame c b ⟨x.val.proj, x.property⟩).symm x.val.snd := by
  have hσ (i : ι) : Continuous fun x : (TotalSpace.proj ⁻¹' e.baseSet : Set (TotalSpace F E)) ↦
      (⟨x.val.proj, e.orthonormalBasis c ⟨x.val.proj, x.property⟩ i⟩ : TotalSpace F E) :=
    (e.continuous_orthonormalBasis c i).comp
      (((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).subtype_mk _)
  -- The coordinates of `x` in the orthonormal basis `b` are its inner products with the
  -- Gram–Schmidt basis vectors.
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    ((hσ i).inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) continuous_subtypeVal).smul
      (continuous_const (y := b i))).congr fun x ↦ ?_
  simp [orthonormalFrame_symm_apply]

open scoped Classical in
/-- The chosen orthonormal frame over each point of the base: the Gram–Schmidt frame
`e.orthonormalFrame c b` over the base set of `e`, and the Gram–Schmidt frame of the preferred
trivialization elsewhere. Only its values over `e.baseSet` matter. -/
def orthonormalFrameAt (y : B) : V ≃ₗᵢ[𝕜] E y :=
  if h : y ∈ e.baseSet then e.orthonormalFrame c b ⟨y, h⟩
  else (trivializationAt F E y).orthonormalFrame c b ⟨y, mem_baseSet_trivializationAt F E y⟩

omit [ContinuousFiberNorm F E] in
/-- Over the base set of `e`, the chosen frame is the Gram–Schmidt frame of `e`. -/
@[simp]
theorem orthonormalFrameAt_of_mem {y : B} (h : y ∈ e.baseSet) :
    orthonormalFrameAt e c b y = e.orthonormalFrame c b ⟨y, h⟩ := by
  simp [orthonormalFrameAt, h]

/-- Over the base set of `e`, the chosen frame applied to a fixed vector is a continuous local
section. -/
theorem continuousOn_totalSpaceMk_orthonormalFrameAt (v : V) :
    ContinuousOn (fun y ↦ TotalSpace.mk' F y (orthonormalFrameAt e c b y v)) e.baseSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (OrthonormalFrameBundle.continuous_iff.1 (e.continuous_orthonormalFrame c b) v).congr
    fun y ↦ by simp

/-- Over the base set of `e`, reading a vector of the total space in the chosen frame is
continuous. -/
theorem continuousOn_orthonormalFrameAt_symm :
    ContinuousOn (fun x : TotalSpace F E ↦ (orthonormalFrameAt e c b x.proj).symm x.snd)
      (TotalSpace.proj ⁻¹' e.baseSet) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (e.continuous_orthonormalFrame_symm_apply c b).congr fun x ↦ by
    simp [orthonormalFrameAt_of_mem e c b x.property]

variable [CompleteSpace V] [FiniteDimensional 𝕜 V]

end Bundle.Trivialization

namespace TauCeti

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [∀ b, FiniteDimensional 𝕜 (E b)]

end TauCeti

namespace TauCeti.OrthonormalFrameBundle

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [CompleteSpace V]

end TauCeti.OrthonormalFrameBundle
