import Papers.WP.Proof.External.Classical.ActualClosedDirectImageExact

/-! A natural additive comparison on the first cohomology of a closed subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.NefFoundations.NativeCuts


attribute [local instance] closedImage_zero

private theorem connecting_natural {Z : TopCat.{0}} [HasExt (AdditiveSheaves Z)]
    (S : ShortComplex (AdditiveSheaves Z)) (h : S.ShortExact)
    (m : S ⟶ S) (s : S.X₃.obj.obj (op ⊤)) :
    topSectionConnecting S h (m.τ₃.hom.app (op ⊤) s) =
      Sheaf.H.map m.τ₁ 1 (topSectionConnecting S h s) := by
  let e := Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens Z))
  have hu : e.symm (m.τ₃.hom.app (op ⊤) s) = Sheaf.H.map m.τ₃ 0 (e.symm s) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have hh := Sheaf.H.equiv₀_naturality (isTerminalTop : IsTerminal (⊤ : Opens Z))
      m.τ₃ (e.symm s)
    exact (hh.symm.trans (congrArg (m.τ₃.hom.app (op ⊤)) (e.apply_symm_apply s))).symm
  change (Sheaf.H.δ h 0 1 rfl) (e.symm (m.τ₃.hom.app (op ⊤) s)) = _
  rw [hu]
  exact Sheaf.H.δ_naturality 0 1 rfl h h m (e.symm s)

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f] [CompactSpace X]

local notation "G" => closedPush f

set_option maxHeartbeats 1700000 in
-- Compare the two native connecting maps on the very same top sections.
/-- Pushing an injective presentation along a closed immersion leaves
the quotient of global sections unchanged. The comparison commutes
with the action of every endomorphism of the source sheaf. -/
theorem closedImage_nativeH1 (F : AdditiveSheaves Y) :
    letI := structureHasExt Y
    letI := structureHasExt X
    ∃ a : F.H 1 →+ ((G).obj F).H 1, Function.Bijective a ∧
      ∀ (p : F ⟶ F) (x : F.H 1), a (Sheaf.H.map p 1 x) =
        Sheaf.H.map ((G).map p) 1 (a x) := by
  let _ := structureHasExt Y
  let _ := structureHasExt X
  let i := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let T := S.map G
  have ht := closedImage_shortExact f S h
  let b := topSectionConnecting S h
  let c := topSectionConnecting T ht
  have hb := topSectionConnecting_surjective S h
  have hc : Function.Surjective c := by
    let _ : Subsingleton (T.X₂.H 1) := directImage_nativeH1_zero f S.X₂ inferInstance
    intro y
    obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ ht y (Subsingleton.elim _ 0) rfl
    let e := Sheaf.H.equiv₀ T.X₃ (isTerminalTop : IsTerminal (⊤ : X.Opens))
    refine ⟨e q, ?_⟩
    change (Sheaf.H.δ ht 0 1 rfl) (e.symm (e q)) = y
    rw [e.symm_apply_apply]
    exact hq
  have hk : b.ker = c.ker :=
    (topSectionConnecting_ker S h).trans (topSectionConnecting_ker T ht).symm
  let a := b.liftOfSurjective hb ⟨c, hk.le⟩
  have ha (s : S.X₃.obj.obj (op ⊤)) : a (b s) = c s :=
    AddMonoidHom.liftOfRightInverse_comp_apply b _ _ _ s
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, rfl⟩ := hb x
    have hs : s ∈ c.ker := (ha s).symm.trans hx
    rw [← hk] at hs
    exact hs
  · intro y
    obtain ⟨s, rfl⟩ := hc y
    exact ⟨b s, ha s⟩
  · intro p x
    obtain ⟨s, rfl⟩ := hb x
    let j := Injective.factorThru (p ≫ i) i
    have hji : i ≫ j = p ≫ i := Injective.comp_factorThru (p ≫ i) i
    let m : S ⟶ S :=
      ⟨p, j, cokernel.map i i p j hji, hji.symm, (cokernel.π_desc _ _ _).symm⟩
    change a (Sheaf.H.map m.τ₁ 1 (topSectionConnecting S h s)) =
      Sheaf.H.map ((G).map p) 1 (a (b s))
    rw [← connecting_natural S h m s, ha s]
    exact (ha (m.τ₃.hom.app (op ⊤) s)).trans
      (connecting_natural T ht ((G).mapShortComplex.map m) s)

end WP.NefFoundations.NativeCuts
