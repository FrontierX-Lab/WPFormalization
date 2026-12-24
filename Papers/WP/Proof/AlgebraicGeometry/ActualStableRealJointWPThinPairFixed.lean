import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairFamily

/-! Short primitive products fix a vertex of the dual tree of the first waist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

variable {w : S.Words} (K : NeckCut S 1 w) (ρ : S.Reps)

local notation "len" d:max => physicalLength (ρ.val.hom d)
local notation "first" => (K.axis 0).deck

def Primitive (G : SurfaceGroup) (d : Deck G) :=
  ∀ c : Deck G, ∀ m : ℕ, 2 ≤ m → c ^ m ≠ d

theorem split_short {d : Deck Γ} (hd : IsAxial (d : PSL2)) (hp : Primitive Γ d)
    (hf : len(first) ∈ Ioo 0 (1 / 2)) (hu : len d ∈ Ioo 0 (1 / 2))
    (hn : ¬ pslConjugateOrInverse d first) :
    ∃ A : PSLAxis Γ, A.deck = d ∧ Disjoint (pslAxisTrace Γ A) (pslAxisTrace Γ (K.axis 0)) := by
  let v : Fin 2 → Deck Γ := ![d,first]
  have ha : IsAxial ((first) : PSL2) := ⟨_,(K.axis 0).isometry,_,(K.axis 0).period_pos,
    (K.axis 0).translates⟩
  have hax (i) : IsAxial (v i : PSL2) := by
    fin_cases i
    · exact hd
    exact ha
  have hp' (i) : Primitive Γ (v i) := by
    fin_cases i
    · exact hp
    exact (K.axis 0).primitive
  have hs (i) : len(v i) ∈ Ioo 0 (1 / 2) := by
    fin_cases i
    · exact hu
    exact hf
  have hn' (i j : Fin 2) (hij : i ≠ j) : ¬ pslConjugateOrInverse (v i) (v j) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hn
    · exact fun h => hn (pslConjugateOrInverse_equivalence.symm h)
    exact (hij rfl).elim
  obtain ⟨A,hA,he⟩ := Mixed.short_family ρ v hax hp'
    (fun i => Mixed.axial ρ _ (hs i).1) (fun i => (hs i).2) hn'
  have he' : pslConjugateOrInverse (A 1).deck (first) := by
    rw [he 1]
    exact (@pslConjugateOrInverse_equivalence Γ).refl _
  refine ⟨A 0,he 0,?_⟩
  rw [pslAxisTrace_eq_of_conjugateOrInverse (A 1) (K.axis 0) he']
  exact hA.2 0 1 (by decide)

theorem short_fixed {d : Deck Γ} (hd : IsAxial (d : PSL2)) (hp : Primitive Γ d)
    (hf : len(first) ∈ Ioo 0 (1 / 2)) (hu : len d ∈ Ioo 0 (1 / 2)) :
    ∃ v : Vertex Γ K.axis, d • v = v := by
  by_cases hn : pslConjugateOrInverse d first
  · exact Controlled.fixed (S := S) (x := d) (Or.inr ⟨0,hn⟩) K.simple
  obtain ⟨A,rfl,hA⟩ := split_short K ρ hd hp hf hu hn
  refine axis_avoids_cut_elliptic Γ K.axis A.deck hd ?_
  rw [axisSet_eq_range _ _ A.isometry _ A.period_pos A.translates,downstairsCut]
  exact disjoint_iUnion_right.mpr fun i => (Subsingleton.elim 0 i) ▸ hA

end PairList

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

variable {w : S.Words} (K : NeckCut S 1 w) (ρ : S.Reps)
local notation "len" d:max => physicalLength (ρ.val.hom d)
local notation "r₀" => Graft.lengths (BorderedWP.toMarkedClass ρ) w

theorem common_short (hg : 3 ≤ S.g) (hf : r₀ ∈ Ioo 0 (1 / 2))
    {i j : Fin S.n} (hne : j ≠ i)
    {a b : Deck Γ} (ha : pslConjugateOrInverse (S.P.generator i) a)
    (hb : pslConjugateOrInverse (S.P.generator j) b)
    (hu : len(b * a) ∈ Ioo 0 (1 / 2)) :
    ∃ v : Vertex Γ K.axis, a • v = v ∧ b • v = v := by
  have hl : len((K.axis 0).deck) ∈ Ioo 0 (1 / 2) := by
    have hw : pslConjugateOrInverse (K.b*K.a) (K.axis 0).deck := by simpa using K.neck 0
    rw [markedPhysicalLength_eq_of_signed_conjugate ρ.val hw]
    rw [← K.names] at hf
    exact hf
  obtain ⟨hd,hp⟩ := interior hg hne ha hb
  obtain ⟨p,hp⟩ := short_fixed K ρ (Walk.native_axial hd hp) hp hl hu
  obtain ⟨q,hq⟩ := Controlled.fixed (S := S) (x := a) (Or.inl (cusp a ⟨i,ha⟩)) K.simple
  obtain ⟨t,ht⟩ := Controlled.fixed (S := S) (x := b) (Or.inl (cusp b ⟨j,hb⟩)) K.simple
  let T := dualGraph Γ K.axis
  let M : Deck Γ → (T ≃g T) := fun g =>
    ⟨componentAction Γ K.axis g,native_dualGraph_adj_equivariant Γ K.axis g _ _⟩
  rw [mul_smul] at hp
  obtain ⟨v,hv,hu⟩ := TreeActions.fixed_sets_meet_of_product_fixes T
    (native_dualGraph_isTree Γ K.axis K.simple) (M b) (M a) (p := t) (q := q) (x := p) ht hq hp
  exact ⟨v,hu,hv⟩

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
