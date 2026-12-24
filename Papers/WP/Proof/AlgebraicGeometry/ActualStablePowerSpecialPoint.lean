import Papers.WP.Proof.AlgebraicGeometry.ActualStableFramedPowerReadout

/-! Read a section of the original stable logarithmic power at a Gauss centre. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {R : Type} [CommRing R] {g n d : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

section Point

variable {X₀ Y₀ : Scheme.{0}} {M : X₀.Modules} {N : Y₀.Modules} {ι κ : Type}
    (O : ι → X₀.Opens)
    (E : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X₀.ringCatSheaf.over (O i)))
    (P : κ → Y₀.Opens)
    (H : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y₀.ringCatSheaf.over (P i)))
    (f : Y₀ ⟶ X₀) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev jump (i j : ι) : Γ(X₀, O i ⊓ O j) := actualOpenFrameTransition O E i j

private theorem inherited_aux (x : actualZariskiLineSectionRing O (jump O E))
    (hs : actualRankOneSectionRing_pullbackToFrames O E f b hO P H hP x ≠ 0) :
    actualZariskiLineSectionRing_pullback O (jump O E) f x ≠ 0 := by
  intro hx
  apply hs
  rw [actualRankOneSectionRing_pullbackToFrames_eq_reframePullback,
    RingHom.comp_apply, hx, map_zero]

end Point

private theorem inherited_nonzero {T : Type} [CommRing T]
    (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (s : power F d) (hs : pull F f (pack F s) ≠ 0) :
    actualZariskiLineSectionRing_pullback (chart F) (coefficient F) (pullback.fst q f)
      (DirectSum.of (power F) d s) ≠ 0 := by
  let G := cartesianStableFamily F f
  let m := actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F f
  exact inherited_aux (chart F) (frames F).frame (chart G) (frames G).frame
    (pullback.fst q f) m (frames F).covers (frames G).covers
    (DirectSum.of (power F) d s) hs

variable [IsLocalRing R]

theorem exists_special {y : ringOf F} (hy : y ∈ actualStablePowerPiece F d)
    (hn : pull F (Spec.algebraMap R (ResidueField R)) y ≠ 0) :
    ∃ (s : power F d) (_ : pack F s = y) (i : Fin (frames F).size)
      (x : genericPoints ↥((q).fiber (closedPoint R))),
      (q).fiberι (closedPoint R) x.val ∈ (X).basicOpen (s.val i) := by
  obtain ⟨s, rfl⟩ := of_piece F hy
  let _ : GeometricallyReduced q := F.prestable.reduced
  refine ⟨s,rfl,?_⟩
  exact exists_nonzero_power_coefficient q (chart F) (coefficient F) s
    (inherited_nonzero F (Spec.algebraMap R (ResidueField R)) s hn)

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
