import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerRecoveryInverse

/-! Two finite pairs of matrix records suffice to reconstruct an inverse pair
of relative morphisms over their jointly tested parameter algebra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D] {g n d m : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- One finite projective presentation, with its chosen ordered list of sections. -/
structure ActualStablePowerColumns (d : ℕ) where
  count : ℕ
  sections : Fin count → ringOf F
  projector : Matrix (Fin count) (Fin count) R
  valid : ActualStablePowerIdempotent F d count sections projector

private theorem columnsExist {k : ℕ} (hF : ActualStablePowerPresentations F k) (hd : k ≤ d) :
    Nonempty (ActualStablePowerColumns F d) := by
  obtain ⟨r, u, E, hu⟩ := hF d hd
  exact ⟨r, u, E, hu⟩

variable (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T))
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T →
      (cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily H (Spec.algebraMap R T)))

/-- Both matrices in this degree are read from genuine marked arrows on every test. -/
def ActualStablePowerMatrixPair
    (u : ActualStablePowerColumns F d) (z : ActualStablePowerColumns H d) : Prop :=
  ∃ (M : Matrix (Fin z.count) (Fin u.count) D) (N : Matrix (Fin u.count) (Fin z.count) D),
    (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords F H u.sections z.sections (a T x) (M.map (ρ T x))) ∧
    (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords H F z.sections u.sections (a T x).symm (N.map (ρ T x)))

local notation "piece" => actualStablePowerPiece
local notation "t" => Spec.algebraMap R D
local notation "Z" => cartesianStableFamily H t
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "p" => F.prestable.projection
local notation "q" => H.prestable.projection

private theorem recoverOne [Algebra ℂ R] {k : ℕ} {I : Type}
    (hRange : 2 < 2 * g + n) (hH : ActualStablePowerPresentations H k)
    (hd : k ≤ d) (hd' : 0 < d)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (u : ActualStablePowerColumns F d) (z : ActualStablePowerColumns H d)
    (u' : ActualStablePowerColumns F (m • d)) (z' : ActualStablePowerColumns H (m • d))
    (h : ActualStablePowerMatrixPair F H X ρ a u z)
    (h' : ActualStablePowerMatrixPair F H X ρ a u' z')
    (s : I → piece F d)
    (hc : ∀ x : Proj (piece F), ∃ i, x ∈ Proj.basicOpen (piece F) (s i).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    (hp : ∀ [Algebra R (ringOf Z)] [IsScalarTower R D (ringOf Z)]
      (v : piece F d → piece Z d) (w : piece F (m • d) → piece Z (m • d)),
      actualPowerTestsDetect (A := ringOf F) (B := ringOf Z) (G := piece F) (H := piece Z) v w →
      Submodule.span D (Set.range fun i => (v ⟨u.sections i, u.valid.2.1 i⟩).val) = piece Z d →
      ∃ f : Proj (piece Z) ⟶ Proj (piece F), f ≫ gradedProjToCoefficients (piece F) =
        gradedProjToCoefficients (piece Z) ≫ t ∧
        actualPowerChartFormula hd' (algebraMap R D) s v f) :
    ∃ B : pullback q t ⟶ pullback p t,
      B ≫ pullback.snd p t = pullback.snd q t ∧
      ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        (a T x).inv.iso.hom ≫ pullback.fst p (Spec.algebraMap R T) =
          markedCartesianRestriction q t (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom))
            (Spec.algebraMap R T) (actualSpecMap_algHom_over (ρ T x)) ≫ B ≫ pullback.fst p t := by
  obtain ⟨M, N, hM, hN⟩ := h
  obtain ⟨M', _, hM', _⟩ := h'
  let : Algebra R (ringOf Z) :=
    ((algebraMap D (ringOf Z)).comp (algebraMap R D)).toAlgebra
  let : IsScalarTower R D (ringOf Z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v, w, det, span, hv, _⟩ :=
    exists_actualStablePowerTestsDetect_of_matrices F H X ρ a hH hd hj
      u.sections z.sections u.projector z.projector u.valid z.valid M N hM hN
      u'.sections z'.sections u'.projector z'.projector u'.valid z'.valid M' hM'
  obtain ⟨f, hf, he⟩ := hp v w det span
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F (C F) hRange
  let hH' := actualStableComplexLogarithmicProj_affinePositiveCover H (C H) hRange
  let hZ := actualStableLogarithmicProj_affinePositiveCover_pullback_arbitraryBase
    H (C H) t (C Z) hH'
  obtain ⟨B, hB, hfst⟩ := exists_actualStablePowerRelativeMapOfProj F H D hF hZ f hf
  refine ⟨B, hB, ?_⟩
  intro T _ _ x
  rw [hfst]
  exact actualStablePowerChartFormula_recovers F (ρ T x) H (a T x)
    hd' s v f he hc gen (hv T x) hF hZ

private theorem reversePair
    (u : ActualStablePowerColumns F d) (z : ActualStablePowerColumns H d)
    (h : ActualStablePowerMatrixPair F H X ρ a u z) :
    ActualStablePowerMatrixPair H F X ρ (fun T _ _ x => (a T x).symm) z u := by
  obtain ⟨M, N, hM, hN⟩ := h
  exact ⟨N, M, hN, hM⟩

/-- Fix two finite sets of columns on both original families before any parameter
algebra is given. Their actual marked matrices on jointly detecting tests then
construct the relative isomorphism recovering the given arrows on every test. -/
theorem exists_actualStablePowerMatrixReconstruction [Algebra ℂ R] {k k' : ℕ}
    (hRange : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F k)
    (hH : ActualStablePowerPresentations H k') (cut : ℕ) :
    ∃ (d e : ℕ) (u : ActualStablePowerColumns F d) (z : ActualStablePowerColumns H d)
        (u' : ActualStablePowerColumns F e) (z' : ActualStablePowerColumns H e),
      cut ≤ d ∧ d ≤ e ∧
      ∀ (A : Type) [CommRing A] [Algebra R A]
        (Y : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
        (σ : ∀ (T : Type) [CommRing T] [Algebra R T], Y T → (A →ₐ[R] T))
        (b : ∀ (T : Type) [CommRing T] [Algebra R T], Y T →
          (cartesianStableFamily F (Spec.algebraMap R T) ≅
            cartesianStableFamily H (Spec.algebraMap R T))),
        (∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : Y T), σ T x y = 0) → y = 0) →
        ActualStablePowerMatrixPair F H Y σ b u z →
        ActualStablePowerMatrixPair F H Y σ b u' z' →
        let c := Spec.algebraMap R A
        ∃ i : pullback p c ≅ pullback q c,
          i.hom ≫ pullback.snd q c = pullback.snd p c ∧
          ∀ (T : Type) [CommRing T] [Algebra R T] (x : Y T),
            (b T x).hom.iso.hom ≫ pullback.fst q (Spec.algebraMap R T) =
              markedCartesianRestriction p c (Spec.map (CommRingCat.ofHom (σ T x).toRingHom))
                (Spec.algebraMap R T) (actualSpecMap_algHom_over (σ T x)) ≫
                i.hom ≫ pullback.fst q c := by
  obtain ⟨N, hN⟩ := exists_actualStablePowerProjTransport F H hRange
  obtain ⟨L, hL⟩ := exists_actualStablePowerProjTransport H F hRange
  let l := max (max N L) (max cut (max k k'))
  have hNd : N ≤ l := by unfold l; omega
  have hLd : L ≤ l := by unfold l; omega
  have hk : k ≤ l.factorial :=
    le_trans (by unfold l; omega : k ≤ l) (Nat.self_le_factorial l)
  have hk' : k' ≤ l.factorial :=
    le_trans (by unfold l; omega : k' ≤ l) (Nat.self_le_factorial l)
  have hcut : cut ≤ l.factorial :=
    le_trans (by unfold l; omega : cut ≤ l) (Nat.self_le_factorial l)
  obtain ⟨u⟩ := columnsExist F hF hk
  obtain ⟨z⟩ := columnsExist H hH hk'
  obtain ⟨I, _, s, hc, hg, hf⟩ := hN l hNd
  obtain ⟨J, _, t', hc', hg', hf'⟩ := hL l hLd
  obtain ⟨j, hj⟩ := hf u.count (fun i => ⟨u.sections i, u.valid.2.1 i⟩)
  obtain ⟨j', hj'⟩ := hf' z.count (fun i => ⟨z.sections i, z.valid.2.1 i⟩)
  let m := max j j' + 1
  have hm : j ≤ m := by unfold m; omega
  have hm' : j' ≤ m := by unfold m; omega
  have hle : l.factorial ≤ m • l.factorial :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  obtain ⟨u'⟩ := columnsExist F hF (hk.trans hle)
  obtain ⟨z'⟩ := columnsExist H hH (hk'.trans hle)
  refine ⟨_, _, u, z, u', z', hcut, hle, ?_⟩
  intro A _ _ Y σ b hσ h h'
  obtain ⟨B, hB, hb⟩ :=
    recoverOne F H Y σ b hRange hH hk' (Nat.factorial_pos l) hσ u z u' z' h h'
      s hc hg (hj m hm A)
  obtain ⟨A', hA, ha⟩ :=
    recoverOne H F Y σ (fun T _ _ x => (b T x).symm) hRange hF hk (Nat.factorial_pos l)
      hσ z u z' u' (reversePair F H Y σ b u z h) (reversePair F H Y σ b u' z' h')
      t' hc' hg' (hj' m hm' A)
  obtain ⟨ab, ba⟩ := actualStablePowerRecovery_inverse F H Y σ b hRange hF hH hσ
    A' B hA hB ha hb
  exact ⟨⟨A', B, ab, ba⟩, hA, ha⟩

end WP.AlgebraicGeometry.MarkedCurves
