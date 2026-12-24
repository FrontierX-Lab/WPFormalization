import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairEmbedding

/-! Identify the unpacked simultaneous tests with raw pair moments on distinct original cusps. -/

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

attribute [local instance] Graft.disc Graft.free

local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
variable {w : S.Words} (K : NeckCut S 1 w) (P : Enumeration K.extend.D 1)
    (M : Graft.Placement K P)
local notation "T₀" => retained K P

theorem genus : (T₀).g = S.g := by
  have he := K.euler ℓ
  have hn : K.extend.D.components = 2 := by simpa using (Fintype.card_congr P.index).symm
  have hs : (∑ c, K.extend.D.genus c) = (T₀).g := by
    rw [← P.index.sum_comp K.extend.D.genus,
      Fin.sum_univ_succAbove _ P.root,P.genus,zero_add,Fin.sum_univ_one]
    rfl
  change (∑ c, K.extend.D.genus c) + 1 + 1 = S.g + K.extend.D.components at he
  omega

variable {q : List ℝ} {T : Fixed}

def turn (S : Fixed) (g : S.G) (y : S.X) : S.X := g • y

theorem all_move (h : Small q) (A : Pairs S q.length) (U : Profile S)
    (y : U.surface.X) (g : S.G) :
    All S q A (Graft.lengths (S := U.surface) (turn U.surface g y)) ↔
      All S q A (Graft.lengths (S := U.surface) y) := by
  apply forall_congr'
  intro k
  have hk := h _ (List.get_mem q k)
  exact close_move (S := U.surface) hk.1 hk.2 y g

theorem all_add (i j : Cusp S) (hne : j ≠ i)
    (u : Cusp T ↪ Cusp S) (hu : ∀ k, (u k).val ≠ i.val ∧ (u k).val ≠ j.val)
    (A : Pairs T q.length) (R : ℝ) (d : S.Words → ℝ) :
    All S (R::q) (add i j hne u hu A) d ↔ close S i.val j.val R d ∧
      All S q (A.trans u) d := by
  constructor
  · intro h
    exact ⟨h 0,fun k => h k.succ⟩
  rintro ⟨h,h'⟩ k
  cases k using Fin.cases
  · exact h
  next k => exact h' k


def sees (U : Profile S) (y : U.surface.X) : S.Words → ℝ :=
  Graft.lengths (S := U.surface) y

def Recognizes (S : Fixed) (q : List ℝ) (B : Graft.Tests S) (A : Pairs S q.length) :=
  ∀ (U : Profile S) (y : U.surface.X), sees U y ∈ B ↔ All S q A (sees U y)

variable {B : Graft.Tests (retained K P)} (A : Pairs (retained K P) q.length)

theorem tail_test {i j : Fin S.n} (h : Ends S i j w)
    (hc : P.index P.root = K.extend.D.cuspVertex i) (hg : 3 ≤ S.g)
    (hs : Small q) (hA : Recognizes (T₀) q B A) :
    ∃ u : Cusp (T₀) ↪ Cusp S,
      (∀ k, (u k).val ≠ i ∧ (u k).val ≠ j) ∧
      ∀ (U : Profile S) (y : U.surface.X), sees U y w ∈ Ioo 0 (1 / 2) →
        ((fun t => sees U y (link K P M t)) ∈ B ↔ All S q (A.trans u) (sees U y)) := by
  obtain ⟨u,hu,h₀⟩ := selected K P M h hc
  refine ⟨u,hu,fun U y hy => ?_⟩
  obtain ⟨V,z,hz⟩ := read_child K P M U y hy.1
  have hx : sees V z = fun t => sees U y (link K P M t) := hz
  refine (show _ ↔ All (T₀) q A (fun t => sees U y (link K P M t)) from
    hx ▸ hA V z).trans ?_
  apply forall_congr'
  intro k
  have he : A (k,true) ≠ A (k,false) := A.injective.ne (by simp)
  exact (h₀ U y hg hy _ _ he _ (hs _ (List.get_mem q k)).2).symm

theorem sees_move (U : Profile S) (y : U.surface.X) (a : U.surface.G) (x : S.Words) :
    sees U (turn U.surface a⁻¹ y) x = sees U y (a • x) :=
  congrArg Prod.snd (readWords_move (S := U.surface) y a x)


set_option maxHeartbeats 950000 in
-- The markings and profile changes are definitionally equal at each induction step.
theorem identify {q : List ℝ} {D : Graft.Tests S} (h : DisjointEvent S q D)
    (hs : Small q) (hg : 3 ≤ S.g) : ∃ A, Recognizes S q D A := by
  induction h with
  | nil Y =>
    refine ⟨⟨fun z => Fin.elim0 z.1,fun z => Fin.elim0 z.1⟩,?_⟩
    exact fun _ _ => ⟨fun _ k => Fin.elim0 k,fun _ => mem_univ _⟩
  | @cons Y i j v r q hv hi hj hr _ C E he M D _ ih =>
    have ht : Small q := fun t h => hs t (.tail _ h)
    have hl : r ≤ 1 / 2 := (hs _ (.head _)).2
    obtain ⟨A,hA⟩ := ih ht (hg.trans_eq (genus C E).symm)
    obtain ⟨u,hu,hu'⟩ := tail_test C E M A hv he hg ht hA
    let a : Cusp Y := ⟨i,hi⟩
    let b : Cusp Y := ⟨j,hj⟩
    have hn : b ≠ a := fun h => hv.ne (congrArg Subtype.val h)
    refine ⟨add a b hn u hu A,fun U y => ?_⟩
    rw [all_add]
    have h₀ := first_orbit (change_ends U hv) hg hl y
    have ht' (g : U.surface.G) (hw : sees U y (g • v) ∈ Ioo 0 r) :
        (fun t => sees U y (g • link C E M t)) ∈ D ↔ All Y q (A.trans u) (sees U y) := by
      have hz : sees U (turn U.surface g⁻¹ y) v ∈ Ioo 0 (1 / 2) := by
        rw [sees_move]
        exact ⟨hw.1,hw.2.trans_le hl⟩
      have hh := hu' U _ hz
      have hf := hh.trans (all_move ht (A.trans u) U y g⁻¹)
      simp_rw [sees_move] at hf
      exact hf
    constructor
    · rintro ⟨g,hg',hd'⟩
      exact ⟨h₀.mpr ⟨g,hg'⟩,(ht' g hg').mp hd'⟩
    rintro ⟨h₁,h₂⟩
    obtain ⟨g,hg'⟩ := h₀.mp h₁
    exact ⟨g,hg',(ht' g hg').mpr h₂⟩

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

def raw (S : Fixed) (q : List ℝ) (A : Pairs S q.length) : Set S.Q :=
  {x | ∀ k, pairMoment (A (k,false)).val (A (k,true)).val x < (q.get k)^2 / 2}

theorem raw_meas (q : List ℝ) (A : Pairs S q.length) : MeasurableSet (raw S q A) := by
  rw [raw,ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pairMoment _ _) measurable_const

theorem raw_eq {q : List ℝ} {B : Graft.Tests S} {A : Pairs S q.length} (h : Recognizes S q B A)
    (hs : Small q) : event B = raw S q A := by
  ext x
  have he := h (Graft.profile S) (S.section_exists.choose x)
  refine he.trans ?_
  apply forall_congr'
  intro k
  have hk := hs _ (List.get_mem q k)
  have hh := moment (S := S) (A (k,false)).val (A (k,true)).val hk.1 hk.2
    (S.section_exists.choose x)
  rw [S.section_exists.choose_spec.2] at hh
  exact hh.symm

open Sweep
variable {g n : ℕ} (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)

local notation "S₀" => root hg (n + q.length)
local notation "r₀" => q.map Prod.snd

include hr in
theorem small : Small (r₀) := by
  intro r h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨(hr z hz).1,(hr z hz).2.1⟩

theorem raw_exists :
    ∃ A : Pairs (S₀) (r₀).length,
      simultaneous hg hn q hr hd = raw (S₀) (r₀) A := by
  obtain ⟨A,hA⟩ := identify (chosen_spec hg hn q hr hd).1 (small q hr) hg
  exact ⟨A,raw_eq hA (small q hr)⟩

def indices := (raw_exists hg hn q hr hd).choose

theorem raw_joint_mass :
    ((S₀).ν (raw (S₀) (r₀) (indices hg hn q hr hd))).toReal =
      boxIntegral (labelMass g n) q 0 := by
  rw [indices,← (raw_exists hg hn q hr hd).choose_spec]
  exact joint_mass hg hn q hr hd

open Cutting

def TestsOnPairs : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ)), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → ∀ (hd : (q.map Prod.fst).Nodup) (hr : rectangle q),
    ((root hg (n + q.length)).ν
      (raw (root hg (n + q.length)) (q.map Prod.snd) (indices hg hn q hr hd))).toReal =
      boxIntegral (boundaryValue g n) q 0

theorem primitive_iff : Descendant.PrimitiveBoundary ↔ TestsOnPairs := by
  rw [Graft.cusp_iff]
  constructor
  · intro h g n hg hn q hp hs hd hr
    rw [indices,← (raw_exists hg hn q hr hd).choose_spec]
    exact h g n hg hn q hp hs hd hr
  intro h g n hg hn q hp hs hd hr
  rw [(raw_exists hg hn q hr hd).choose_spec]
  exact h g n hg hn q hp hs hd hr

theorem higher_iff : HigherBoundary ↔ TestsOnPairs :=
  actual_boundary_from_three.symm.trans primitive_iff

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
