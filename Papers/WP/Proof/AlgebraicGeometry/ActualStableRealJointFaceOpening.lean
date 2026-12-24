import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceCatalogue

/-! Uniform actual pants covers on a convergent sequence of length vectors. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading

open WP.V5.Local.MarkedReference WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary WP.External.HyperbolicPacking
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)

structure Opening (S : Fixed) where
  point : ℕ → Fin S.n → ℝ
  positive : ∀ k i, 0 < point k i
  limit : Tendsto point atTop (𝓝 S.L)
  label : Fin S.n
  active : 0 < S.L label ∨ S.L = 0
  cuff : Fin (pantsDimension S.g S.n)

namespace Opening

variable {S : Fixed} (T : Opening S)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

abbrev Param := (↑(insert S.L (range T.point)) : Type)

instance : CompactSpace T.Param :=
  isCompact_iff_compactSpace.mp T.limit.isCompact_insert_range

def origin : T.Param := ⟨S.L,mem_insert _ _⟩

def step (k : ℕ) : T.Param := ⟨T.point k,mem_insert_of_mem _ (mem_range_self _)⟩

theorem tendsto : Tendsto T.step atTop (𝓝 T.origin) :=
  Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr T.limit

theorem nonnegative (x : T.Param) (i : Fin S.n) : 0 ≤ x.val i := by
  rcases x with ⟨x,hx⟩
  rcases hx with rfl|⟨k,rfl⟩
  · exact S.hp i
  exact (T.positive k i).le

theorem good (x : T.Param) : 0 < x.val T.label ∨ x.val = 0 := by
  rcases x with ⟨x,hx⟩
  rcases hx with rfl|⟨k,rfl⟩
  · exact T.active
  exact Or.inl (T.positive k T.label)

def surface (x : T.Param) : Fixed := ⟨S.g,S.n,S.hs,x.val,T.nonnegative x⟩

variable {J : Type} (D : J → S.Decomposition)

theorem uniform (h : Catalogue S D) : ∃ B : ℝ, ∀ x, Covered (T.surface x) D B := by
  let l := classicalLift (Deck S.Source.val) S.Source.val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck S.Source.val) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck S.Source.val) S.Source.val.property.2
  obtain ⟨B,hB⟩ := exists_actual_reference_fixed_length_uniform_pants_cut
    (actualWPPants S.g S.n S.hs) l S.L S.hp
  have hv : Continuous (fun x : T.Param => ∑ i, x.val i) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)
  obtain ⟨C,hC⟩ := (isCompact_range hv).bddAbove
  refine ⟨max B (cap S.g S.n C),?_⟩
  rintro ⟨x,hx⟩
  rcases hx with rfl|⟨k,rfl⟩
  · apply catalogue_cover _ _ h
    intro ρ
    obtain ⟨a,ha,hb⟩ := hB ρ
    exact ⟨a,ha,fun i => (hb i).trans (le_max_left _ _)⟩
  apply catalogue_cover (T.surface (T.step k)) D h
  intro ρ
  have hsum : ∑ i, T.point k i ≤ C := hC (mem_range_self (T.step k))
  obtain ⟨a,ha,hb⟩ := positive_cut (actualWPPants S.g S.n S.hs)
    (Fin.pos T.label) (T.positive k) hsum ρ
  exact ⟨a,ha,fun i => (hb i).trans (le_max_right _ _)⟩

end Opening

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
