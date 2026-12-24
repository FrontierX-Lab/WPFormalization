import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePoleExtension

/-! On an integral component the paired function has at most a simple pole.
After removing it, the function is a ground scalar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

variable (a : pointed F p (r + 1) ⟶ power F 1)

variable {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
local notation "R" => charts F f
local notation "B" => actualZariskiGluedLine_restrictTransition (opens F) (units F) f
local notation "away" => actualZariskiLinePowerSections_nonvanishing (R) (B)

variable [IsClosedImmersion p] (z : Along F f r)
local notation "C" => actualSectionComplement p

theorem pair_pole (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V))
    (w : Γ(Y, f ⁻¹ᵁ C)) (hw : ProductOff F p a f z w) :
    res (inf_le_left : f ⁻¹ᵁ V ⊓ f ⁻¹ᵁ C ≤ f ⁻¹ᵁ V)
        (f.app V (read F p (inc F p (r + 1)) h s)) * res inf_le_right w =
    res inf_le_left (f.app V (read F p a h s) * value F f z (f.preimage_mono h)) := by
  let l : V ⊓ C ≤ V := inf_le_left
  let k : V ⊓ C ≤ C := inf_le_right
  change res (f.preimage_mono l) (f.app V (read F p (inc F p (r + 1)) h s)) *
    res (f.preimage_mono k) w =
    res (f.preimage_mono l) (f.app V (read F p a h s) * value F f z (f.preimage_mono h))
  rw [hw i _ (l.trans h) k, portion, map_mul, ← along_res F f l, ← along_res F f l,
    off_pole F p a h l k, map_mul, value_res, mul_assoc]

variable [IsIntegral Y] [IsAffineHom f] (y : pt K ⟶ Y) [IsClosedImmersion y]

theorem component_constant (hc : IsPullback y (𝟙 _) f p) (π : Y ⟶ pt K) (hy : y ≫ π = 𝟙 _)
    (P : PrestableFieldFibre π k)
    (hV : IsAffineOpen V) (hx : p (IsLocalRing.closedPoint K) ∈ V)
    (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)) (hu : IsUnit (read F p a h s))
    (w : Γ(Y, f ⁻¹ᵁ C)) (hw : ProductOff F p a f z w)
    (hg : y (IsLocalRing.closedPoint K) ∉ away z ∨ ¬ Subsingleton (nativeStructureCohomology π 1)) :
    ∃ c : K, res le_top (constants π c) = w ∧
      f.app V (read F p a h s) * value F f z (f.preimage_mono h) =
        f.app V (read F p (inc F p (r + 1)) h s) * res le_top (constants π c) := by
  let t := read F p (inc F p (r + 1)) h s
  obtain ⟨hr,he⟩ := point_cartier F p a h s hu
  have he' := pull_generator p hV hx t hr he f y hc (hV.preimage f)
  have hm : y (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ V := by
    change (y ≫ f) (IsLocalRing.closedPoint K) ∈ V
    rw [hc.w,Category.id_comp]
    exact hx
  refine transported_constant y π hy P (hV.preimage f) hm _ he' _
    (pull_complement p f y hc) w (pair_pole F p a f z h s w hw) ?_
  rw [Scheme.basicOpen_mul, value_open]
  exact hg.imp_left (fun hz hj => hz hj.2.2)

theorem component_covered (hc : IsPullback y (𝟙 _) f p) (π : Y ⟶ pt K) (hy : y ≫ π = 𝟙 _)
    (P : PrestableFieldFibre π k)
    (hV : IsAffineOpen V) (hx : p (IsLocalRing.closedPoint K) ∈ V)
    (h : V ≤ O i) (s : Γ(pointed F p (r + 1),V)) (hu : IsUnit (read F p a h s))
    (hn : (away z : Set Y).Nonempty)
    (hg : y (IsLocalRing.closedPoint K) ∉ away z ∨ ¬ Subsingleton (nativeStructureCohomology π 1)) :
    Set.range f ⊆ (live F p a : Set X) ∧ f ⁻¹ᵁ C ≤ away z := by
  obtain ⟨w,hw⟩ := pair_off F p a f z
  obtain ⟨c,he,hh⟩ := component_constant F p a f z y hc π hy P hV hx h s hu w hw hg
  have hn' : c ≠ 0 := by
    intro h₀
    rw [h₀,map_zero,map_zero,mul_zero] at hh
    have hunit := hu.map (f.app V).hom
    have hz := hunit.mul_left_cancel (hh.trans (mul_zero _).symm)
    have hm : y (IsLocalRing.closedPoint K) ∈ f ⁻¹ᵁ V := by
      change (y ≫ f) (IsLocalRing.closedPoint K) ∈ V
      rw [hc.w,Category.id_comp]
      exact hx
    obtain ⟨x,hx'⟩ := nonempty_preirreducible_inter (f ⁻¹ᵁ V).isOpen (away z).isOpen
      (show (f ⁻¹ᵁ V : Set Y).Nonempty from ⟨_,hm⟩) hn
    have hy' : x ∈ Y.basicOpen (value F f z (f.preimage_mono h)) := by
      rw [value_open]
      exact hx'
    rw [hz,Scheme.basicOpen_zero] at hy'
    exact hy'
  have hw' : IsUnit w := he ▸ (((isUnit_iff_ne_zero.mpr hn').map (constants π).hom).map
    (res (le_top : f ⁻¹ᵁ C ≤ ⊤)))
  have hl := pair_open F p a f z w hw
  rw [Scheme.basicOpen_of_isUnit Y hw'] at hl
  refine ⟨?_,hl.trans inf_le_right⟩
  rintro _ ⟨x,rfl⟩
  by_cases hmem : f x ∈ Set.range p
  · obtain ⟨u,he'⟩ := hmem
    rw [← he',Subsingleton.elim u (IsLocalRing.closedPoint K)]
    apply (mem_live F p a).mpr
    exact ⟨i,V,h,s,(Scheme.basicOpen_of_isUnit (X) hu).ge hx⟩
  · exact (hl.trans inf_le_left) (show x ∈ f ⁻¹ᵁ C from hmem)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
