import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRelabelTrace

/-! Simultaneous continuation of all supported sheets in a neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace FramedCover

variable (U : FramedCover) (i : Idx) (z y : (P i).coordinates.domain)

abbrev flow (k : Fin U.n) (a : U.FibreAt i z k) :=
  Pieces.branch z.property (U.piece k).inside a

structure Regular : Prop where
  inj : ∀ k, Function.Injective fun a : U.FibreAt i z k => U.flow i z k a y.val
  cover : ∀ k (b : U.FibreAt i y k), ∃ a : U.FibreAt i z k, U.flow i z k a y.val = b.val
  side : ∀ k (a : U.FibreAt i z k),
    (U.flow i z k a y.val).1 ∈ (U.piece k).support →
      U.flow i z k a y.val ∈ Pieces.Fibre (R₀) i (U.piece k).target y.val (U.piece k).support
  analytic : ∀ a : U.Sheets i z, AnalyticPoints (U.chart i z a).point y.val
  left : ∀ a : U.Sheets i z, ∀ᶠ t in 𝓝 y.val, (U.chart i z a).point t ≫
    (R₀ i (U.destination i z a)).span.left = (P i).coordinates.point t
  right : ∀ a : U.Sheets i z, ∀ᶠ t in 𝓝 y.val, U.position i z a t ∈
    (P (U.destination i z a)).coordinates.domain ∧ (U.chart i z a).point t ≫
      (R₀ i (U.destination i z a)).span.right =
        (P (U.destination i z a)).coordinates.point (U.position i z a t)
  analytic_position : ∀ a : U.Sheets i z, AnalyticAt ℂ (U.position i z a) y.val

theorem regular_near : ∀ᶠ w in 𝓝 z, U.Regular i z w := by
  let _ := U.sheetsFintype i z
  have ht := continuous_subtype_val.continuousAt (x := z)
  have he : ∀ᶠ w in 𝓝 z.val, ∀ a : U.Sheets i z,
      AnalyticPoints (U.chart i z a).point w ∧
      (∀ᶠ t in 𝓝 w, (U.chart i z a).point t ≫ (R₀ i (U.destination i z a)).span.left =
        (P i).coordinates.point t) ∧
      (∀ᶠ t in 𝓝 w, U.position i z a t ∈ (P (U.destination i z a)).coordinates.domain ∧
        (U.chart i z a).point t ≫ (R₀ i (U.destination i z a)).span.right =
          (P (U.destination i z a)).coordinates.point (U.position i z a t)) ∧
      AnalyticAt ℂ (U.position i z a) w := by
    refine eventually_all.mpr fun a => ?_
    let h := U.chart i z a
    exact (eventually_eventually_nhds.mpr h.lift.analytic).and
      ((eventually_eventually_nhds.mpr h.lift.projects).and
      ((eventually_eventually_nhds.mpr (h.side.mono fun _ hr => hr.2)).and
      h.analytic.eventually_analyticAt))
  filter_upwards [ht.eventually he,ht.eventually (eventually_all.mpr fun k =>
    Pieces.branch_injective (R₀) z.property (U.piece k).compact (U.piece k).inside),
    ht.eventually (eventually_all.mpr fun k =>
      Pieces.branches_cover (R₀) z.property (U.piece k).compact (U.piece k).inside)]
      with w hw hj hc
  refine ⟨hj,?_,?_,fun a => (hw a).1,fun a => (hw a).2.1,fun a => (hw a).2.2.1,
    fun a => (hw a).2.2.2⟩
  · intro k b
    obtain ⟨a,ha⟩ := hc k b.val b.property
    exact ⟨a,ha.symm⟩
  · intro k a h
    exact ⟨h,(hw ⟨k,a⟩).2.1.self_of_nhds,(hw ⟨k,a⟩).2.2.1.self_of_nhds.2⟩

namespace Regular

variable {U i z y} (h : U.Regular i z y)

def extend (a : U.Sheets i y) : U.Sheets i z := ⟨a.1,(h.cover a.1 a.2).choose⟩

theorem extend_spec (a : U.Sheets i y) :
    U.flow i z a.1 (h.extend a).2 y.val = a.2.val :=
  (h.cover a.1 a.2).choose_spec

theorem injective : Function.Injective h.extend := by
  rintro ⟨k,a⟩ ⟨l,b⟩ he
  obtain ⟨rfl,he'⟩ := Sigma.mk.inj he
  have hs : (h.cover k a).choose = (h.cover k b).choose := eq_of_heq he'
  have ha := (h.cover k a).choose_spec
  rw [hs] at ha
  have hb : a = b := Subtype.ext (ha.symm.trans (h.cover k b).choose_spec)
  rw [hb]

def embedding : U.Sheets i y ↪ U.Sheets i z := ⟨h.extend,h.injective⟩

theorem missing (b : U.Sheets i z) (hb : b ∉ Set.range h.embedding) :
    U.position i z b y.val ∉ (U.piece b.1).support := by
  intro hc
  let a : U.FibreAt i y b.1 := ⟨_,h.side b.1 b.2 hc⟩
  apply hb
  refine ⟨⟨b.1,a⟩,?_⟩
  have he : (h.cover b.1 a).choose = b.2 := h.inj b.1 (h.cover b.1 a).choose_spec
  exact congrArg (Sigma.mk b.1) he

theorem missing_weight (b : U.Sheets i z) (hb : b ∉ Set.range h.embedding) :
    U.weight i z b =ᶠ[𝓝 y.val] fun _ => 0 := by
  have ht := (h.analytic_position b).continuousAt
  filter_upwards [ht.eventually
    ((U.piece b.1).compact.isClosed.isOpen_compl.mem_nhds (h.missing b hb))] with t ht'
  exact by_contra fun hn => ht' ((U.piece b.1).supported _ hn)

end Regular
end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
