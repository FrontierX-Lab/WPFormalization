import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairThrough

/-! Identify the actual chamber stabilizer and embed its old cusps injectively. -/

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
open Graft WP.V5.Local.BasedCarrier
namespace PairList

variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (K : NeckCut S 1 w)
open MeasureTheory
local notation "Γ" => S.Source.val
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hi" => (hκ).1
local notation "hs" => (hκ).2.1
local notation "hd" => (hκ).2.2
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "axes" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m₀" c:max => orderedNativeMixedLift S.Source l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer S.Source l S.P κ hi hs hd hf c
local notation "V₀" c:max => originalNativeRegluingChamber S.Source l S.P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max =>
  original_finite_cut_deck_inclusion S.Source l F (z c) (G c) (m₀ c) rfl
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

variable {k : ℕ}
local notation "kids" P:max x:max => (P).family (K.stable l) S.L S.hp x
local notation "res" P:max x:max => (P).residual (K.stable l) S.L S.hp x

variable (P : Enumeration (K.data l) 1) (M : Markings l K P)
local notation "c₀" => node P
local notation "T₀" => ((res P (positiveOnes 1)).kids 0)
local notation "f₀" => embed M c₀

def nativeCut : NeckCut S 1 w where
  a := K.a
  b := K.b
  names := K.names
  axis := axes
  simple := hsimple
  neck i := pslConjugateOrInverse_equivalence.trans (K.neck i)
    ((referenceWordClass_eq_iff _ _).mp
      (original_referenceWordClass_native_axis S.Source.val l (K.axis i)).symm)

theorem stabilize :
    (∀ d, (f₀) d • (V₀ c₀) = V₀ c₀) ∧
      ∀ g : Deck Γ, g • (V₀ c₀) = V₀ c₀ → ∃ d, (f₀) d = g := by
  let J := (((M c₀).equivalence).trans (m₀ c₀).equivalence.symm).trans (I c₀)
  have he (d) : (J d).val = (f₀) d :=
    original_native_regluing_stabilizer_eq_complete_child_inclusion S.Source l S.P κ
      hi hs hd hf c₀ ((M c₀).equivalence d)
  refine ⟨fun d => ?_,?_⟩
  · rw [← he]
    exact (J d).property
  intro g hg
  obtain ⟨d,h⟩ := J.surjective ⟨g,hg⟩
  exact ⟨d,(he d).symm.trans (congrArg Subtype.val h)⟩

abbrev Cusp (S : Fixed) := {k : Fin S.n // S.L k = 0}

theorem inject_old :
    ∃ (u : Cusp (T₀) ↪ Cusp S),
      ∀ k, (Q).cuspVertex (u k).val = c₀ ∧
        pslConjugateOrInverse (S.P.generator (u k).val) ((f₀) ((T₀).P.generator k.val)) := by
  let e := (Fintype.equivFin ((Q).Boundary c₀)).trans (P.perm c₀)
  have hx (k : Cusp (T₀)) :
      ∃ t : Cusp S, ∃ ht : (Q).cuspVertex t.val = c₀, e (.inl ⟨t.val,ht⟩) = k.val := by
    obtain ⟨d,hd'⟩ := e.surjective k.val
    have he : (T₀).L (e d) = 0 := hd'.symm ▸ k.property
    change inherited (Q) c₀ S.L (positiveOnes 1).val ((P.perm c₀).symm (P.perm c₀
      (Fintype.equivFin ((Q).Boundary c₀) d))) = 0 at he
    rw [Equiv.symm_apply_apply,inherited,Equiv.symm_apply_apply] at he
    rcases d with d|d
    · exact ⟨⟨d.val,he⟩,d.property,hd'⟩
    exact (one_ne_zero he).elim
  choose u hu he using hx
  have hu' : Injective u := by
    intro k m hm
    apply Subtype.ext
    rw [← he k,← he m]
    have heq : (u k).val = (u m).val := congrArg Subtype.val hm
    exact congrArg e (congrArg Sum.inl (Subtype.ext heq))
  refine ⟨⟨u,hu'⟩,fun k => ⟨hu k,?_⟩⟩
  rw [← he k]
  exact original_reference_marked_chamber_cusp_word_reindex S.Source l κ hi hs hd hf S.P
    c₀ (P.perm c₀) (T₀).P (M c₀) ⟨(u k).val,hu k⟩


theorem restrict_words (ρ : S.Reps)
    (hx : 0 < Graft.lengths (BorderedWP.toMarkedClass ρ) w) :
    ∃ (x : PositiveLengths 1) (σ : ((res P x).kids 0).Reps),
      ∀ t, Graft.lengths (BorderedWP.toMarkedClass ρ) (liftWords l K P M t) =
        Graft.lengths (BorderedWP.toMarkedClass σ) t := by
  let y := Graft.lengths (BorderedWP.toMarkedClass ρ) w
  let x : PositiveLengths 1 := ⟨fun _ => y,fun _ => hx⟩
  have hlen (j : Fin 1) : physicalLength (ρ.val.hom ((axes) j).deck) = x.val j := by
    have hh := (nativeCut l K).neck j
    have he : pslConjugateOrInverse (K.b * K.a) ((axes) j).deck := by
      rw [ite_eq_right (by omega)] at hh
      exact hh
    rw [markedPhysicalLength_eq_of_signed_conjugate ρ.val he]
    change _ = Graft.lengths (BorderedWP.toMarkedClass ρ) w
    exact congrArg (Graft.lengths (BorderedWP.toMarkedClass ρ)) K.names
  have hu := child_admissible (S := S) l κ hi hs hd hf c₀ ((kids P x) c₀)
    (P.perm c₀) (M c₀) x.val ρ hlen (P.lengths (K.stable l) S.L S.hp x c₀)
  refine ⟨x,⟨_,hu⟩,fun t => ?_⟩
  induction t using Quotient.inductionOn with
  | _ b =>
    change physicalLength (ρ.val.hom ((f₀) b.2 * (f₀) b.1)) =
      physicalLength (ρ.val.hom ((f₀) (b.2 * b.1)))
    rw [map_mul (f₀)]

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

attribute [local instance] Graft.disc Graft.free

local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
variable {w : S.Words} (K : NeckCut S 1 w) (P : Enumeration K.extend.D 1)
    (M : Graft.Placement K P)
local notation "T₀" => retained K P

theorem read_child (U : Profile S) (y : U.surface.X) (hy : 0 < Graft.lengths y w) :
    ∃ (V : Profile (T₀)) (z : V.surface.X),
      Graft.lengths z = fun t => Graft.lengths (S := U.surface) y (link (S := S) K P M t) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  obtain ⟨x,σ,hσ⟩ := restrict_words (S := U.surface) ℓ (changeCut K U) P M ρ hy
  exact ⟨move K U P x,BorderedWP.toMarkedClass σ,(funext hσ).symm⟩

theorem selected {i j : Fin S.n} (h : Ends S i j w)
    (hc : P.index P.root = K.extend.D.cuspVertex i) :
    ∃ u : Cusp (T₀) ↪ Cusp S,
      (∀ k, (u k).val ≠ i ∧ (u k).val ≠ j) ∧
      ∀ (U : Profile S) (y : U.surface.X), 3 ≤ S.g →
        Graft.lengths y w ∈ Ioo 0 (1 / 2) →
      ∀ (k m : Cusp (T₀)) (_ : m ≠ k) (R : ℝ), R ≤ 1 / 2 →
        (close S (u k).val (u m).val R (Graft.lengths (S := U.surface) y) ↔
          close (T₀) k.val m.val R
            (fun t => Graft.lengths (S := U.surface) y (link (S := S) K P M t))) := by
  obtain ⟨u,hu⟩ := inject_old ℓ K P M
  have hn : node P ≠ K.extend.D.cuspVertex i := by
    rw [← hc]
    exact P.index.injective.ne (Fin.succAbove_ne _ _)
  refine ⟨u,fun k => ⟨?_,?_⟩,?_⟩
  · intro he
    exact hn ((hu k).1.symm.trans (congrArg K.extend.D.cuspVertex he))
  · intro he
    have hj : K.extend.D.cuspVertex j = K.extend.D.cuspVertex i := (h.contacts K).cusp 1
    exact hn ((hu k).1.symm.trans ((congrArg K.extend.D.cuspVertex he).trans hj))
  intro U y hg hw k m hmk R hR
  have hne : (u m).val ≠ (u k).val := fun he => hmk (u.injective (Subtype.ext he))
  obtain ⟨hf,ho⟩ := stabilize ℓ K P M
  exact through (S := U.surface) (T := T₀) (k := k.val) (m := m.val)
    (i := (u k).val) (j := (u m).val) (nativeCut ℓ (changeCut K U)) _ _ hf ho
    ((hu k).2) ((hu m).2) hR hg hne y hw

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

open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.Geometry.HyperbolicModel.Axial

theorem first_orbit {i j : Fin S.n} {w : S.Words} (h : Ends S i j w)
    (hg : 3 ≤ S.g) {R : ℝ} (hl : R ≤ 1 / 2) (y : S.X) :
    close S i j R (Graft.lengths y) ↔
      ∃ a : S.G, Graft.lengths y (a • w) ∈ Ioo 0 R := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  constructor
  · rintro ⟨a,b,ha,hb,hv⟩
    change physicalLength (ρ.val.hom (b*a)) ∈ Ioo 0 R at hv
    obtain ⟨hd,hp⟩ := interior hg h.ne ha hb
    have ht := Mixed.axial ρ (b*a) hv.1
    obtain ⟨A,hA,hj⟩ := Mixed.short_simple ρ (b * a)
      (Walk.native_axial hd hp) hp ht (hv.2.trans_le hl)
    let K : NeckCut S 1 (label a b) :=
      ⟨a,b,rfl,A,hA,fun d => ⟨1,Or.inl (by simpa using hj d)⟩⟩
    obtain ⟨u,hu⟩ := h.either K ha hb
    refine ⟨u,?_⟩
    rcases hu with he|he
    · rw [he]
      exact hv
    rw [he]
    change physicalLength (ρ.val.hom (b⁻¹ * a⁻¹)) ∈ Ioo 0 R
    have heq : b⁻¹ * a⁻¹ = a * (b * a)⁻¹ * a⁻¹ := by group
    rwa [heq,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,length_inv]
  rintro ⟨u,hu⟩
  obtain ⟨a,b,he,_,ha,hb⟩ := h.represent h.realized.some
    (show u • w ∈ MulAction.orbit S.G w from ⟨u,rfl⟩)
  rw [← he] at hu
  exact ⟨a,b,ha,hb,hu⟩

theorem close_move {i j : Fin S.n} {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2)
    (y : S.X) (g : S.G) :
    close S i j R (Graft.lengths (g • y)) ↔ close S i j R (Graft.lengths y) := by
  have he : S.proj (g • y) = S.proj y := ((S.orbit _ _).mpr ⟨g,rfl⟩).symm
  rw [← moment i j hr hl,← moment i j hr hl,he]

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

abbrev Pairs (S : Fixed) (n : ℕ) := (Fin n × Bool) ↪ Cusp S

variable {T : Fixed} {n : ℕ}

def add (i j : Cusp S) (hne : j ≠ i)
    (u : Cusp T ↪ Cusp S) (hu : ∀ k, (u k).val ≠ i.val ∧ (u k).val ≠ j.val)
    (A : Pairs T n) : Pairs S (n + 1) where
  toFun := fun z =>
    Fin.cases (if z.2 then j else i) (fun k => u (A (k,z.2))) z.1
  inj' := by
    rintro ⟨k,a⟩ ⟨l,b⟩ h
    cases k using Fin.cases <;> cases l using Fin.cases
    · cases a <;> cases b <;> simp_all only [Fin.cases_zero,Bool.false_eq_true,
        ite_false,ite_true,hne.symm]
    · rename_i l
      simp only [Fin.cases_zero,Fin.cases_succ] at h
      split at h
      · exact ((hu (A (l,b))).2 (congrArg Subtype.val h.symm)).elim
      exact ((hu (A (l,b))).1 (congrArg Subtype.val h.symm)).elim
    · rename_i k
      simp only [Fin.cases_zero,Fin.cases_succ] at h
      split at h
      · exact ((hu (A (k,a))).2 (congrArg Subtype.val h)).elim
      exact ((hu (A (k,a))).1 (congrArg Subtype.val h)).elim
    · rename_i k l
      simp only [Fin.cases_succ] at h
      exact congrArg (fun z : Fin n × Bool => (z.1.succ,z.2)) (A.injective (u.injective h))

def All (S : Fixed) (q : List ℝ) (A : Pairs S q.length) (d : S.Words → ℝ) :=
  ∀ k : Fin q.length, close S (A (k,false)).val (A (k,true)).val (q.get k) d

def Small (q : List ℝ) := ∀ r ∈ q, 0 < r ∧ r ≤ 1 / 2


end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
