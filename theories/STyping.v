From Stdlib Require Import Utf8 List.
From Sulfur Require Import All.
Import ListNotations.

(* Source theory *)

Inductive sort :=
| sType | sPType | sSProp.

Sulfur Syntax sterm(svar) :=
  | sSort : sort → nat → sterm
  | sPi : sort → sort → sterm → (sterm → sterm) → sterm
  | sLam : sort → sort → sterm → (sterm → sterm) → sterm
  | sApp : sort → sort → sterm → sterm → sterm
                                           
  | sbot : sterm
  | sbotelim : sort → sterm → sterm
                                           
  | sEq : sort → sterm → sterm → sterm
  | srefl : sort → sterm → sterm
  | stransport :
      sort → sort →
      sterm → sterm → sterm → sterm → sterm → (* P u v e pu (A implicit) *)
      sterm

        (* TODO *)
  | sAcc : sort → sterm → sterm → sterm
  | sAcc_intro : sort → sterm → sterm → sterm → sterm
  | sAcc_rect : sort → sterm → sterm → sterm → sterm → sterm → sterm
.

Notation sType_ i := (sSort sType i).
Notation sPType_ i := (sSort sPType i).
Notation sSProp_ := (sSort sSProp 0).

Notation sT := sType.
Notation sP := sPType.
Notation sS := sSProp.

Sulfur Judgment styping : sterm → sterm → Prop
  with context Γ of sterm
    with variable(type_svar) x A => styping x A :=
                                     
| stype_T (i : nat) :
    ─────────────────────────────────────
    styping (sSort sType i) (sSort sType (S i))

| stype_P (i : nat) :
    ─────────────────────────────────────
    styping (sSort sPType i) (sSort sType (S i))

| stype_S :
    ─────────────────────────────────────
    styping (sSort sSProp 0) (sSort sType 0)
  
| stype_Pi (S S' : sort) (i j : nat) A (B : sterm → sterm) :
    styping A (sSort S i) ;
    ⟨ x ↦ A ⊢ styping (B x) (sSort S' j) ⟩
    ─────────────────────────────────────
    styping (sPi S S' A B) (sSort S' (max i j))

| stype_Lam (S S' : sort) (i j : nat) A (B t : sterm → sterm) :
    styping A (sSort S i) ;
    ⟨ x ↦ A ⊢ styping (B x) (sSort S' j) ⟩ ;
    ⟨ x ↦ A ⊢ styping (t x) (B x) ⟩
    ─────────────────────────────────────
    styping (sLam S S' A t) (sPi S S' A B)

| stype_App (S S' : sort) A (B : sterm → sterm) u v :
    styping u (sPi S S' A B) ;
    styping v A
    ─────────────────────────────────────
    styping (sApp S S' u v) (B v)

| stype_Eq (S S' : sort) (i : nat) A u v :
    styping A (sSort S i) ;
    styping u A ;
    styping v A 
    ─────────────────────────────────────
    styping (sEq S u v) (sSort sPType 0)

| stype_refl (S S' : sort) (i : nat) A u :
    styping A (sSort S i) ;
    styping u A 
    ─────────────────────────────────────
    styping (srefl S u) (sEq S u u)

| stype_transport (S S' S'' : sort) (i j : nat) A P u v e pu :
    styping A (sSort S i) ;
    styping P (sPi S sType A (fun _ => sSort S' j)) ;
    styping u A ;
    styping v A ;
    styping e (sEq S u v) ;
    styping pu (sApp S sType P u)
    ─────────────────────────────────────
    styping (stransport S S' P u v e pu) (sApp S sType P v)

| stype_bot :
    ─────────────────────────────────────
    styping sbot (sSort sSProp 0)

| stype_botelim (S : sort) (i : nat) A b :
    styping A (sSort S i) ;
    styping b sbot
    ─────────────────────────────────────
    styping (sbotelim S b) A
    
(* TODO : Acc *)
(* Should R be hardcoded to be in PType? *)  
(*
  | sAcc : sort → sterm → sterm → sterm
  | sAcc_intro : sort → sterm → sterm → sterm → sterm
  | sAcc_rect : sort → sterm → sterm → sterm → sterm → sterm → sterm

Acc : ∀ A : Type, (A → A → Prop) → A → Prop

Acc_intro
     : ∀ (A : Type) (R : A → A → Prop) (x : A), (∀ y : A, R y x → Acc R y) → Acc R x

Acc_rect
     : ∀ (A : Type) (R : A → A → Prop) (P : A → Type),
         (∀ x : A, (∀ y : A, R y x → Acc R y) → (∀ y : A, R y x → P y) → P x)
         → ∀ x : A, Acc R x → P x

*)
    
| stype_conv (S : sort) (i : nat) A A' t :
    styping t A ;
    sconv A A' (sSort S i)
    ─────────────────────────────────────
    styping t A'

with sconv : sterm → sterm → sterm → Prop
  with context Γ :=
         
| sbeta (S S' : sort) A (B b : sterm → sterm) u :
    ⟨ x ↦ A ⊢ styping (b x) (B x) ⟩ ;
    styping u A
    ────────────────────────────────────
    sconv (sApp S S' (sLam S S' A b) u) (b u) (B u)

| scong_Pi (S S' : sort) (i j : nat) A A' (B B' : sterm → sterm) :
    sconv A A' (sSort S i) ;
    ⟨ x ↦ A ⊢ sconv (B x) (B' x) (sSort S' j) ⟩
    ──────────────────────────────────────────
    sconv (sPi S S' A B) (sPi S S' A' B') (sSort S' (max i j))

| scong_lam (S S' : sort) (i : nat) A A' (B b b' : sterm → sterm) :
    sconv A A' (sSort S i) ;
    ⟨ x ↦ A ⊢ sconv (b x) (b' x) (B x) ⟩
    ─────────────────────────────────────
    sconv (sLam S S' A b) (sLam S S' A' b') (sPi S S' A B)

| scong_app (S S' : sort) A (B : sterm → sterm) u u' v v' :
    sconv u u' (sPi S S' A B) ;
    sconv v v' A
    ─────────────────────────────────────
    sconv (sApp S S' u v) (sApp S S' u' v') (B u)
    
| sconv_refl u A :
    styping u A
    ─────────────────────────────────────
    sconv u u A

| sconv_sym u v A :
    sconv u v A
    ─────────────────────────────────────
    sconv v u A

| sconv_trans u v w A :
    sconv u v A ;
    sconv v w A
    ─────────────────────────────────────
    sconv u w A
.
