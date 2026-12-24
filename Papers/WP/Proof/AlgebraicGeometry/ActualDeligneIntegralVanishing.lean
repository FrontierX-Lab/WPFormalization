import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLineWithZero

/-! On the original integral curve of arithmetic genus at least two,
the canonical sections rule out a simple-pole obstruction. -/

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

local notation "H" => actualStableCanonicalLogarithmicLine_arbitraryBase F
local notation "o" => IsLocalRing.closedPoint K
local notation "one" => WP.Geometry.SectionConormal.unit

variable [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
theorem include_section (t : one X ⟶ canonical F) (ht : t ≠ 0) :
    t ≫ actualStableMarkedLogarithmicTwist_inclusion F (canonical F) ≠ 0 := by
  intro h
  have he : t ≫ includeCanonical F = 0 := by
    rw [includeCanonical, ← Category.assoc, h, zero_comp]
  apply ht
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply canonical_inj F W.unop
  change (t ≫ includeCanonical F).app W.unop z = (includeCanonical F).app W.unop 0
  rw [he,map_zero]
  rfl

set_option maxHeartbeats 1400000 in
-- Read the original canonical space through the native H¹ duality theorem.
theorem canonical_zero (hg : 2 ≤ g) (hr : 0 < r) (x : pt K ⟶ X) (hx : x ≫ q = 𝟙 _) :
    let f := 𝟙 (X)
    let W := @actualZariskiLinePowerSections_nonvanishing _ _ (charts F f)
      (actualZariskiGluedLine_restrictTransition O U f) r
    ∃ s : Along F f r, (W s : Set X).Nonempty ∧ x o ∉ W s := by
  let _ := stable_reduced F
  let _ := stable_noetherian F
  let _ : IsProper q := F.prestable.proper
  let _ : (X).IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  let L (u : X) := actualRelativeCanonicalModuleFrameChoice_arbitraryBase q
    (fun K _ f => (F.prestable.geometricFibres K f).nodal) u
  let E := actualLocalUnitFrame_rationalFibre (canonical F) (L (x o)).originalOpen
    (actualCanonicalModuleAtlasLine_frame L (x o)) x (L (x o)).originalOpen_mem
  have he : 2 ≤ Module.finrank K
      (((affineGroundModuleSheafFunctor q).obj (canonical F)).obj.obj (op ⊤)) := by
    rw [show canonical F = actualCanonicalModuleAtlasLine L from rfl,
      actualPrestableCanonicalGlobalSections_finrank q (stable_fibre F) L]
    exact hg
  obtain ⟨t,ht,hz⟩ := exists_actualFramedLine_nonzeroSection_zeroAtRationalPoint q
    (canonical F) x hx E he
  let j := actualStableMarkedLogarithmicTwist_inclusion F (canonical F)
  exact section_with_zero F (𝟙 (X)) hr ((Scheme.Modules.pullbackId (X)).app H) x
    (t ≫ j) (include_section F t ht) (by rw [Functor.map_comp,hz,zero_comp])

theorem integral_vanish [IsIntegral X] (hp : p ≫ q = 𝟙 _) (hg : 2 ≤ g)
    (hr : 2 < 2 * g + n) (hr' : 0 < r) : a = 0 := by
  by_contra ha
  let _ : IsProper q := F.prestable.proper
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p hp
  let _ : JacobsonSpace ↥(X) := LocallyOfFiniteType.jacobsonSpace q
  let P := stable_fibre F
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints (pole_nonempty p P.dimension)
    (actualSectionComplement p).isOpen.isLocallyClosed
  let x := pointOfClosedPoint q y hy'
  have hx : x ≫ q = 𝟙 _ := pointOfClosedPoint_comp q y hy'
  have hz : x (o) ∈ actualSectionComplement p := by
    rw [show x (o) = y from pointOfClosedPoint_apply q y hy' _]
    exact hy
  obtain ⟨z,hn,hm⟩ := canonical_zero F hg hr' x hx
  obtain ⟨i,V,hV,hx',h,s,hu⟩ := exceptional F p a hr hr' ha
  have hG : ¬ Subsingleton (nativeStructureCohomology q 1) := by
    intro hh
    have hgen : Module.finrank K (nativeStructureCohomology q 1) = g := P.genus
    rw [Module.finrank_zero_iff.mpr hh] at hgen
    omega
  have h' := component_covered F p a (𝟙 (X)) z p (IsPullback.id_vert p) q hp P hV hx'
    h s hu hn (Or.inr hG)
  exact hm (h'.2 hz)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
