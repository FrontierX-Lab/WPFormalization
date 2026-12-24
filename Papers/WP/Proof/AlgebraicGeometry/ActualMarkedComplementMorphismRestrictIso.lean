import Mathlib.AlgebraicGeometry.Restrict

/-! The identified actual marked complement is the marked map's ordinary open restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A marked map that identifies the actual marked complements has that literal
complement as the preimage of the target complement. -/
theorem actualMarkedComplement_preimage {S X Y : Scheme.{0}}
    (s : S ⟶ X) (t : S ⟶ Y) (f : X ⟶ Y) (hMark : s ≫ f = t)
    (U : X.Opens) (V : Y.Opens) (hU : (U : Set X) = (Set.range s)ᶜ)
    (hV : (V : Set Y) = (Set.range t)ᶜ)
    (E : U.toScheme ≅ V.toScheme) (hRestrict : U.ι ≫ f = E.hom ≫ V.ι) : f ⁻¹ᵁ V = U := by
  have hImage (x : U.toScheme) : f (U.ι x) = V.ι (E.hom x) := by
    exact congrArg (fun g : U.toScheme ⟶ Y => g x) hRestrict
  ext x
  change f x ∈ V ↔ x ∈ U
  constructor
  · intro hx
    by_contra hxU
    have hs : x ∈ Set.range s := by
      by_contra hn
      apply hxU
      change x ∈ (U : Set X)
      rw [hU]
      exact hn
    obtain ⟨z, rfl⟩ := hs
    have hz : f (s z) = t z := congrArg (fun m : S ⟶ Y => m z) hMark
    rw [hz] at hx
    exact (hV ▸ (show t z ∈ (V : Set Y) from hx)) (Set.mem_range_self z)
  · intro hx
    let x' : U.toScheme := ⟨x, hx⟩
    have hx' : f x = V.ι (E.hom x') := hImage x'
    rw [hx']
    exact (E.hom x').property

/-- A marked map that identifies the actual marked complements is an isomorphism on the
literal target-open restriction. -/
theorem actualMarkedComplement_restrict_isIso {S X Y : Scheme.{0}}
    (s : S ⟶ X) (t : S ⟶ Y) (f : X ⟶ Y) (hMark : s ≫ f = t)
    (U : X.Opens) (V : Y.Opens) (hU : (U : Set X) = (Set.range s)ᶜ)
    (hV : (V : Set Y) = (Set.range t)ᶜ)
    (E : U.toScheme ≅ V.toScheme) (hRestrict : U.ι ≫ f = E.hom ≫ V.ι) : IsIso (f ∣_ V) := by
  let hPreimage := actualMarkedComplement_preimage s t f hMark U V hU hV E hRestrict
  let e := X.isoOfEq hPreimage ≪≫ E
  have he : (f ∣_ V) = e.hom := by
    apply (cancel_mono V.ι).mp
    change (f ∣_ V) ≫ V.ι = (X.isoOfEq hPreimage ≪≫ E).hom ≫ V.ι
    rw [morphismRestrict_ι, Iso.trans_hom, Category.assoc, ← hRestrict, ← Category.assoc,
      Scheme.isoOfEq_hom_ι]
  rw [he]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
