import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationCentres
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneExceptionalSmooth

/-! A chart meeting a finite reduced split divisor only in the
prescribed point. The restricted equation generates its kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

attribute [local instance] Split.Divisor.finite Split.Divisor.reduced
  Split.Divisor.closed Split.Divisor.lft

variable (B : Split.Divisor F d) (y : B.Z)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
local notation "pt" => Split.point q B.f y
local notation "res" => openCoefficientRestriction

theorem isolate (hj : B.f y ∈ dom j) :
    ∃ V : (X).Opens, IsAffineOpen V ∧ B.f y ∈ V ∧ V ≤ dom j ∧
      ∀ z : B.Z, B.f z ∈ V → z = y := by
  let _ : IsProper q := F.prestable.proper
  have hc (z : B.Z) : IsClosed ({B.f z} : Set X) := by
    let s := Split.point q B.f z
    let _ : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id q s
      (Split.point_ground q B.f z)
    rw [← Split.point_value q B.f z p₀, ← Set.image_singleton]
    exact s.isClosedEmbedding.isClosedMap _ isClosed_singleton
  let L := Set.range (fun z : {z : B.Z // z ≠ y} => B.f z.val)
  have hL : IsClosed L := by
    rw [← L.biUnion_of_singleton]
    apply (Set.finite_range _).isClosed_biUnion
    rintro _ ⟨z,rfl⟩
    exact hc _
  have hm : B.f y ∈ (dom j : Set X) ∩ Lᶜ :=
    ⟨hj,by rintro ⟨z,hz⟩; exact z.property (B.f.isClosedEmbedding.injective hz)⟩
  obtain ⟨_,⟨V,hV,rfl⟩,ha,hl⟩ := (X).isBasis_affineOpens.exists_subset_of_mem_open hm
    ((dom j).isOpen.inter hL.isOpen_compl)
  exact ⟨V,hV,ha,fun _ h => (hl h).1,
    fun z hz => Classical.byContradiction fun h => (hl hz).2 ⟨⟨z,h⟩,rfl⟩⟩

theorem single {V : (X).Opens} (h : ∀ z : B.Z, B.f z ∈ V → z = y) :
    RingHom.ker (B.f.app V).hom = RingHom.ker ((pt).app V).hom := by
  ext a
  change B.f.app V a = 0 ↔ (pt).app V a = 0
  rw [← isNilpotent_iff_eq_zero,
    B.Z.isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact,
    ← Scheme.preimage_basicOpen,← isNilpotent_iff_eq_zero (x := (pt).app V a),
    (ground).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact,
    ← Scheme.preimage_basicOpen]
  constructor
  · intro he
    apply bot_unique
    intro z hz
    change (pt) z ∈ (X).basicOpen a at hz
    rw [Split.point_value] at hz
    have hh : y ∈ B.f ⁻¹ᵁ (X).basicOpen a := hz
    rw [he] at hh
    exact hh.elim
  intro he
  apply bot_unique
  intro z hz
  have hz' := h z ((X).basicOpen_le a hz)
  subst z
  have hh : (pt) p₀ ∈ (X).basicOpen a := by rw [Split.point_value]; exact hz
  change p₀ ∈ (pt) ⁻¹ᵁ (X).basicOpen a at hh
  rw [he] at hh
  exact hh.elim

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
