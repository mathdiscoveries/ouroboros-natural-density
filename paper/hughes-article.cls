
\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{hughes-article}[2026/11/23 v2.0 Hughes Central-style research article class]

\newif\ifhcs@onecol
\hcs@onecolfalse
\DeclareOption{onecolumn}{\hcs@onecoltrue}
\DeclareOption{twocolumn}{\hcs@onecolfalse}
\DeclareOption*{\PassOptionsToClass{\CurrentOption}{article}}
\ProcessOptions\relax

\ifhcs@onecol
  \LoadClass[letterpaper]{article}
\else
  \LoadClass[letterpaper,twocolumn]{article}
\fi

\ifhcs@onecol
  \renewcommand{\normalsize}{%
    \@setfontsize\normalsize{10.5}{12.6}%
    \abovedisplayskip 6pt plus 2pt minus 2pt
    \abovedisplayshortskip 2pt plus 2pt
    \belowdisplayshortskip 4pt plus 2pt minus 1pt
    \belowdisplayskip \abovedisplayskip
    \let\@listi\@listI
  }
  \renewcommand{\small}{\@setfontsize\small{9.5}{11.4}}
  \renewcommand{\footnotesize}{\@setfontsize\footnotesize{8.5}{10.3}}
  \renewcommand{\scriptsize}{\@setfontsize\scriptsize{7.5}{9.0}}
  \renewcommand{\tiny}{\@setfontsize\tiny{6.2}{7.5}}
  \renewcommand{\large}{\@setfontsize\large{11.8}{14.2}}
  \renewcommand{\Large}{\@setfontsize\Large{13.5}{16.2}}
  \renewcommand{\LARGE}{\@setfontsize\LARGE{15.5}{18.6}}
  \renewcommand{\huge}{\@setfontsize\huge{17.5}{21.0}}
  \renewcommand{\Huge}{\@setfontsize\Huge{20.0}{24.0}}
\else
  \renewcommand{\normalsize}{%
    \@setfontsize\normalsize{9.5}{11.4}%
    \abovedisplayskip 5pt plus 2pt minus 2pt
    \abovedisplayshortskip 2pt plus 2pt
    \belowdisplayshortskip 3pt plus 2pt minus 1pt
    \belowdisplayskip \abovedisplayskip
    \let\@listi\@listI
  }
  \renewcommand{\small}{\@setfontsize\small{8.6}{10.4}}
  \renewcommand{\footnotesize}{\@setfontsize\footnotesize{7.8}{9.5}}
  \renewcommand{\scriptsize}{\@setfontsize\scriptsize{7.0}{8.4}}
  \renewcommand{\tiny}{\@setfontsize\tiny{5.8}{7.0}}
  \renewcommand{\large}{\@setfontsize\large{10.8}{13.0}}
  \renewcommand{\Large}{\@setfontsize\Large{12.5}{15.0}}
  \renewcommand{\LARGE}{\@setfontsize\LARGE{14.5}{17.5}}
  \renewcommand{\huge}{\@setfontsize\huge{16.5}{19.8}}
  \renewcommand{\Huge}{\@setfontsize\Huge{19.0}{22.8}}
\fi
\normalsize

\RequirePackage[
  letterpaper,
  left=0.68in,
  right=0.68in,
  top=0.72in,
  bottom=0.68in,
  columnsep=0.25in,
  headheight=26pt,
  headsep=8pt,
  footskip=20pt
]{geometry}

\RequirePackage{amsmath,amsthm}
\RequirePackage[quiet]{fontspec}
\RequirePackage{unicode-math}
\setmainfont{texgyrepagella}[
  Extension=.otf,
  UprightFont=*-regular,
  BoldFont=*-bold,
  ItalicFont=*-italic,
  BoldItalicFont=*-bolditalic
]
\setmathfont{texgyrepagella-math.otf}
\setmathfont{STIXTwoMath-Regular.otf}[
  range={"2132,"2141,"22D4,"23B0,"23B1,"25B4,"25B5,"25BE,"25BF,"25C7,"2605,
         "2983,"2984,"2985,"2986,"29F5,"29F8,"2A5E,
         "2AB5,"2AB6,"2AB7,"2AB8,"2AB9,"2ABA,"2AC5,"2AC6,"2ACB,"2ACC},
  Scale=MatchLowercase
]
\setmathfont{texgyrepagella-math.otf}[range={}]
\AtBeginDocument{%
  \providecommand{\nsucceq}{\nsucccurlyeq}%
  \providecommand{\npreceq}{\npreccurlyeq}%
  \providecommand{\nleqslant}{\nleq}%
  \providecommand{\ngeqslant}{\ngeq}%
}
\newif\ifhcs@mathleft@it
\newcommand*\hcs@mathleft@peek{%
  \ifx\@let@token f%
    \ifhcs@mathleft@it\mkern 3.2mu\else\mkern 2.6mu\fi
  \else\ifx\@let@token j%
    \ifhcs@mathleft@it\mkern 1.8mu\else\mkern 1.4mu\fi
  \else\ifx\@let@token\jmath
    \ifhcs@mathleft@it\mkern 1.8mu\else\mkern 1.4mu\fi
  \else\ifx\@let@token\chi
    \ifhcs@mathleft@it\mkern 1.4mu\else\mkern 1.0mu\fi
  \else\ifx\@let@token g%
    \ifhcs@mathleft@it\mkern 1.2mu\else\mkern 0.8mu\fi
  \fi\fi\fi\fi\fi
}
\newcommand*\hcs@mathleft{%
  \ifinalign@
    \expandafter\@gobble
  \else
    \ifdim\fontdimen1\font>0pt\relax
      \hcs@mathleft@ittrue
    \else
      \hcs@mathleft@itfalse
    \fi
    \expandafter\@firstofone
  \fi
  {\futurelet\@let@token\hcs@mathleft@peek}%
}
\AddToHook{begindocument/end}{%
  \everymath\expandafter{\the\everymath\hcs@mathleft}%
}
\setsansfont{texgyreheros}[
  Extension=.otf,
  UprightFont=*-regular,
  BoldFont=*-bold,
  ItalicFont=*-italic,
  BoldItalicFont=*-bolditalic,
  Scale=0.90
]
\setmonofont{DejaVuSansMono.ttf}[
  BoldFont=DejaVuSansMono-Bold.ttf,
  ItalicFont=DejaVuSansMono-Oblique.ttf,
  BoldItalicFont=DejaVuSansMono-BoldOblique.ttf,
  Scale=0.79
]
\RequirePackage{newunicodechar}
\newfontface\hcs@mathglyph{texgyrepagella-math.otf}[Scale=0.90]
\newunicodechar{∣}{{\hcs@mathglyph ∣}}
\newunicodechar{∤}{{\hcs@mathglyph ∤}}
\newunicodechar{⟨}{{\hcs@mathglyph ⟨}}
\newunicodechar{⟩}{{\hcs@mathglyph ⟩}}
\newunicodechar{↪}{{\hcs@mathglyph ↪}}
\newunicodechar{↦}{{\hcs@mathglyph ↦}}
\newunicodechar{ℓ}{{\hcs@mathglyph ℓ}}
\newunicodechar{＼}{{\hcs@mathglyph ∖}}
\newunicodechar{／}{/}
\newfontface\hcs@stixglyph{STIXTwoMath-Regular.otf}[Scale=0.90]
\newcommand*\hcs@glyph[2]{\ifmmode\Uchar"#2\relax\else{#1\Uchar"#2\relax}\fi}
\newcommand*\hcs@bigop[1]{%
  \ifmmode\Umathchar"1"0"#1\relax\else{\hcs@mathglyph\Uchar"#1\relax}\fi}
\newcommand*\hcs@stix[2]{%
  \ifmmode#1{\text{\hcs@stixglyph\Uchar"#2\relax}}%
  \else{\hcs@stixglyph\Uchar"#2\relax}\fi}
\newunicodechar{⦃}{\hcs@stix\mathopen{2983}}
\newunicodechar{⦄}{\hcs@stix\mathclose{2984}}
\newunicodechar{⧸}{\hcs@stix\mathbin{29F8}}
\newunicodechar{⧵}{\hcs@stix\mathbin{29F5}}
\newunicodechar{◇}{\hcs@stix\mathord{25C7}}
\newunicodechar{□}{\hcs@glyph\hcs@mathglyph{25A1}}
\newunicodechar{⊢}{\hcs@glyph\hcs@mathglyph{22A2}}
\newunicodechar{⊣}{\hcs@glyph\hcs@mathglyph{22A3}}
\newunicodechar{⊨}{\hcs@glyph\hcs@mathglyph{22A8}}
\newunicodechar{⊩}{\hcs@glyph\hcs@mathglyph{22A9}}
\newunicodechar{⊬}{\hcs@glyph\hcs@mathglyph{22AC}}
\newunicodechar{⊭}{\hcs@glyph\hcs@mathglyph{22AD}}
\newunicodechar{⟦}{\hcs@glyph\hcs@mathglyph{27E6}}
\newunicodechar{⟧}{\hcs@glyph\hcs@mathglyph{27E7}}
\newunicodechar{⊸}{\hcs@glyph\hcs@mathglyph{22B8}}
\newunicodechar{⇓}{\hcs@glyph\hcs@mathglyph{21D3}}
\newunicodechar{⇑}{\hcs@glyph\hcs@mathglyph{21D1}}
\newunicodechar{⟶}{\hcs@glyph\hcs@mathglyph{27F6}}
\newunicodechar{⟺}{\hcs@glyph\hcs@mathglyph{27FA}}
\newunicodechar{≺}{\hcs@glyph\hcs@mathglyph{227A}}
\newunicodechar{≻}{\hcs@glyph\hcs@mathglyph{227B}}
\newunicodechar{≼}{\hcs@glyph\hcs@mathglyph{227C}}
\newunicodechar{≽}{\hcs@glyph\hcs@mathglyph{227D}}
\newunicodechar{≾}{\hcs@glyph\hcs@mathglyph{227E}}
\newunicodechar{≿}{\hcs@glyph\hcs@mathglyph{227F}}
\newunicodechar{⇌}{\hcs@glyph\hcs@mathglyph{21CC}}
\newunicodechar{⊻}{\hcs@glyph\hcs@mathglyph{22BB}}
\newunicodechar{⟪}{\hcs@glyph\hcs@mathglyph{27EA}}
\newunicodechar{⟫}{\hcs@glyph\hcs@mathglyph{27EB}}
\newunicodechar{ℏ}{\hcs@glyph\hcs@mathglyph{210F}}
\newunicodechar{‖}{\hcs@glyph\hcs@mathglyph{2016}}
\newunicodechar{⊗}{\hcs@glyph\hcs@mathglyph{2297}}
\newunicodechar{⊕}{\hcs@glyph\hcs@mathglyph{2295}}
\AtBeginDocument{\newunicodechar{†}{\hcs@glyph\hcs@mathglyph{2020}}}
\newunicodechar{⋂}{\hcs@bigop{22C2}}
\newunicodechar{⋃}{\hcs@bigop{22C3}}
\newunicodechar{⨅}{\hcs@bigop{2A05}}
\newunicodechar{⨆}{\hcs@bigop{2A06}}
\newunicodechar{ℬ}{\hcs@glyph\hcs@mathglyph{212C}}
\newunicodechar{ℰ}{\hcs@glyph\hcs@mathglyph{2130}}
\newunicodechar{ℱ}{\hcs@glyph\hcs@mathglyph{2131}}
\newunicodechar{∥}{\hcs@glyph\hcs@mathglyph{2225}}
\newunicodechar{≀}{\hcs@glyph\hcs@mathglyph{2240}}
\newunicodechar{⊎}{\hcs@glyph\hcs@mathglyph{228E}}
\newunicodechar{⊓}{\hcs@glyph\hcs@mathglyph{2293}}
\newunicodechar{⊔}{\hcs@glyph\hcs@mathglyph{2294}}
\newunicodechar{⋊}{\hcs@glyph\hcs@mathglyph{22CA}}
\newunicodechar{⋖}{\hcs@glyph\hcs@mathglyph{22D6}}
\newunicodechar{⟮}{\hcs@glyph\hcs@mathglyph{27EE}}
\newunicodechar{⟯}{\hcs@glyph\hcs@mathglyph{27EF}}
\newunicodechar{⟹}{\hcs@glyph\hcs@mathglyph{27F9}}
\newunicodechar{⪰}{\hcs@glyph\hcs@mathglyph{2AB0}}
\newunicodechar{𝒞}{\hcs@glyph\hcs@mathglyph{1D49E}}
\newunicodechar{𝒟}{\hcs@glyph\hcs@mathglyph{1D49F}}
\newunicodechar{𝒦}{\hcs@glyph\hcs@mathglyph{1D4A6}}
\newunicodechar{𝒪}{\hcs@glyph\hcs@mathglyph{1D4AA}}
\newunicodechar{𝒮}{\hcs@glyph\hcs@mathglyph{1D4AE}}
\newunicodechar{𝒰}{\hcs@glyph\hcs@mathglyph{1D4B0}}
\newunicodechar{𝓝}{\hcs@glyph\hcs@mathglyph{1D4DD}}
\newunicodechar{𝔭}{\hcs@glyph\hcs@mathglyph{1D52D}}
\newunicodechar{𝔸}{\hcs@glyph\hcs@mathglyph{1D538}}
\newunicodechar{𝔽}{\hcs@glyph\hcs@mathglyph{1D53D}}
\RequirePackage{microtype}

\RequirePackage{graphicx}
\RequirePackage{booktabs}
\RequirePackage{longtable}
\RequirePackage{colortbl}
\RequirePackage{array}
\RequirePackage{enumitem}
\RequirePackage[table]{xcolor}
\RequirePackage{fancyhdr}
\RequirePackage{titlesec}
\RequirePackage{caption}
\RequirePackage{tikz}
\usetikzlibrary{positioning,arrows.meta,calc}
\RequirePackage[skins,breakable]{tcolorbox}
\RequirePackage{verbatim}
\RequirePackage{fancyvrb}
\AddToHook{env/verbatim/begin}{\microtypesetup{protrusion=false}}
\AddToHook{env/Verbatim/begin}{\microtypesetup{protrusion=false}}
\RequirePackage{flafter}
\RequirePackage{etoolbox}
\RequirePackage{multicol}
\PassOptionsToPackage{hyphens}{url}
\RequirePackage[colorlinks=true,linkcolor=hcsLinkBlue,citecolor=hcsLinkBlue,urlcolor=hcsLinkBlue]{hyperref}
\def\UrlBreaks{\do\/\do-\do.\do_}
\def\UrlNoBreaks{\do\:}

\definecolor{hcsNavy}{HTML}{1B4F72}      %
\definecolor{hcsLinkBlue}{HTML}{0055CC}  %
\definecolor{hcsDarkNavy}{HTML}{163A54}  %
\definecolor{hcsGold}{HTML}{D49B1A}      %
\definecolor{hcsAmberInk}{HTML}{8A5A00}  %
\definecolor{hcsAmberBg}{HTML}{FDF6E7}   %
\definecolor{hcsGreen}{HTML}{1E6B45}     %
\definecolor{hcsGreenBg}{HTML}{EAF5EF}   %
\definecolor{hcsRed}{HTML}{A62626}       %
\definecolor{hcsRedBg}{HTML}{FCEAEA}     %
\definecolor{hcsTint}{HTML}{EDF3F7}      %
\definecolor{hcsPanel}{HTML}{F2F4F6}     %
\definecolor{hcsRule}{HTML}{A6BCCB}      %
\definecolor{hcsConditional}{HTML}{7A4E8A} %
\definecolor{hcsImplication}{HTML}{2A6F7F} %
\definecolor{hcsMuted}{HTML}{4A5568}     %
\definecolor{hcsInk}{HTML}{1A1A1A}       %

\color{hcsInk}

\raggedbottom
\emergencystretch=3.2em
\mathchardef\hcs@comma=\mathcode`\,
\mathcode`\,="8000
{\catcode`\,=\active \gdef,{\hcs@comma\penalty200\relax}}
\setlist{itemsep=2pt, topsep=3pt, parsep=0pt, leftmargin=1.5em}
\renewcommand{\topfraction}{0.90}
\renewcommand{\bottomfraction}{0.85}
\renewcommand{\textfraction}{0.08}
\renewcommand{\floatpagefraction}{0.75}
\renewcommand{\dbltopfraction}{0.90}
\renewcommand{\dblfloatpagefraction}{0.75}
\setlength{\textfloatsep}{9pt plus 2pt minus 2pt}
\setlength{\dbltextfloatsep}{9pt plus 2pt minus 2pt}
\setlength{\intextsep}{7pt plus 2pt minus 2pt}
\setlength{\@fpsep}{20pt plus 8pt minus 4pt}
\setlength{\@dblfpsep}{20pt plus 8pt minus 4pt}

\newcommand*\@seriesaccent{MATHDISCOVERIES}
\newcommand*\@seriesmain{Mathematical Preprint}
\newcommand*\@articletype{Research Preprint}
\newcommand*\@draftnotice{%
  AI-assisted preprint.
  No human mathematician has yet refereed the proof.%
}
\newcommand*\@affiliations{}
\newcommand*\@suppinfo{}
\newcommand*\@paperdate{}
\newcommand*\@graphicalabstract{}
\newcommand*\@abstracttext{}
\newcommand*\@msccodes{}
\newcommand*\@classificationlabel{MSC 2020}
\newcommand*\hcs@pdfsubject{}
\newcommand*\@keywords{}
\newcommand*\@verificationscope{}
\newcommand*\hcs@pdftitle{}
\newcommand*\@footerleft{AI-assisted preprint $\cdot$ Not yet journal-refereed}
\newcommand*\@footerright{mathdiscoveries.org (2026)}

\newcommand*\seriesaccent[1]{\renewcommand*\@seriesaccent{#1}}
\newcommand*\seriesmain[1]{\renewcommand*\@seriesmain{#1}}
\newcommand*\articletype[1]{\renewcommand*\@articletype{#1}}
\newcommand*\headerurl[1]{} %
\newcommand*\draftnotice[1]{\renewcommand*\@draftnotice{#1}}
\newcommand*\affiliations[1]{\renewcommand*\@affiliations{#1}}
\newcommand*\suppinfo[1]{\renewcommand*\@suppinfo{#1}}
\newcommand*\paperdate[1]{\renewcommand*\@paperdate{#1}}
\newcommand\graphicalabstract[1]{\renewcommand\@graphicalabstract{#1}}
\newcommand\abstracttext[1]{\renewcommand\@abstracttext{#1}}
\newcommand*\msccodes[1]{\renewcommand*\@msccodes{#1}}
\newcommand*\classificationlabel[1]{\renewcommand*\@classificationlabel{#1}}
\newcommand*\pdfsubjecttext[1]{\renewcommand*\hcs@pdfsubject{#1}}
\newcommand*\subjectclassifications[2]{%
  \renewcommand*\@classificationlabel{#1}%
  \renewcommand*\@msccodes{#2}%
}
\newcommand*\hcsclasssep[1]{%
  ;\hspace{6pt}{\sffamily\bfseries\fontsize{7.6}{9.2}\selectfont\color{hcsNavy}#1:\hspace{3pt}}%
}
\newcommand*\keywords[1]{\renewcommand*\@keywords{#1}}
\newcommand\verificationscope[1]{\renewcommand\@verificationscope{#1}}
\newcommand*\pdftitletext[1]{\renewcommand*\hcs@pdftitle{#1}}
\newcommand*\footerleft[1]{\renewcommand*\@footerleft{#1}}
\newcommand*\footerright[1]{\renewcommand*\@footerright{#1}}

\newcommand*\claimid[1]{}

\newcommand*\hcsmaxfrontmatterfrac{0.68}

\newif\ifhcs@tbloaded
\hcs@tbloadedfalse
\newif\ifhcs@tbscoperendered
\hcs@tbscoperenderedfalse
\newif\ifhcs@tbsectionrendered
\hcs@tbsectionrenderedfalse
\newif\ifhcs@verboverflow
\hcs@verboverflowfalse
\newif\ifhcs@inwideeq
\hcs@inwideeqfalse
\newdimen\hcs@maxverbwidth
\hcs@maxverbwidth=0pt
\newdimen\hcs@availverbwidth
\hcs@availverbwidth=\textwidth

\newcommand*\hcsMarkTBLoaded{\global\hcs@tbloadedtrue}
\newcommand*\hcsMarkTBScopeRendered{\global\hcs@tbscoperenderedtrue}
\newcommand*\hcsMarkTBSectionRendered{\global\hcs@tbsectionrenderedtrue}

\AtBeginDocument{%
  \ifdefempty{\hcs@pdftitle}{%
    \hypersetup{pdfauthor={Tyler B. Hughes},pdftitle={\@title}}%
  }{%
    \hypersetup{pdfauthor={Tyler B. Hughes},pdftitle={\hcs@pdftitle}}%
  }%
  \ifdefempty{\hcs@pdfsubject}{%
    \ifdefempty{\@msccodes}{}{%
      \ifdefempty{\@classificationlabel}{%
        \hypersetup{pdfsubject={\@msccodes}}%
      }{%
        \hypersetup{pdfsubject={\@classificationlabel: \@msccodes}}%
      }%
    }%
  }{%
    \hypersetup{pdfsubject={\hcs@pdfsubject}}%
  }%
  \ifdefempty{\@keywords}{}{\hypersetup{pdfkeywords={\@keywords}}}%
}

\newcommand*\hcs@sbadge{%
  \tikz[baseline=(char.base)]{%
    \node[shape=circle,fill=hcsNavy,text=white,inner sep=1.2pt,
          font=\sffamily\bfseries\fontsize{6.5}{6.5}\selectfont] (char) {S};%
  }%
}

\newcommand*\hcs@pillbadge[1]{%
  \colorbox{hcsDarkNavy}{%
    \makebox[1.35in][c]{%
      \rule{0pt}{7.5pt}\color{white}\sffamily\fontsize{7.5}{8}\selectfont #1%
    }%
  }%
}

\pagestyle{fancy}
\fancyhf{}
\renewcommand{\headrulewidth}{0.8pt}
\renewcommand{\headrule}{\hbox to\headwidth{\color{hcsNavy}\leaders\hrule height \headrulewidth\hfill}}
\renewcommand{\footrulewidth}{0pt}

\fancyhead[L]{%
  \raisebox{1.5pt}{\sffamily\bfseries\fontsize{8.5}{9}\selectfont\color{hcsNavy}\@seriesmain}%
}
\fancyhead[R]{%
  \raisebox{1pt}{\hcs@pillbadge{\@articletype}}%
}
\fancyfoot[L]{%
  \sffamily\fontsize{7}{8.5}\selectfont\color{hcsMuted}\@footerleft%
}
\fancyfoot[C]{%
  \sffamily\bfseries\fontsize{8.5}{9}\selectfont\color{hcsInk}\thepage%
}
\fancyfoot[R]{%
  \sffamily\fontsize{7}{8.5}\selectfont\color{hcsMuted}\@footerright%
}

\fancypagestyle{hcsfirst}{%
  \fancyhf{}%
  \renewcommand{\headrulewidth}{0pt}%
  \renewcommand{\footrulewidth}{0.6pt}%
  \renewcommand{\footrule}{\hbox to\headwidth{\color{hcsRule}\leaders\hrule height \footrulewidth\hfill}}%
  \fancyfoot[L]{%
    \sffamily\fontsize{7}{8.5}\selectfont\color{hcsMuted}\@footerleft%
  }%
  \fancyfoot[C]{%
    \sffamily\bfseries\fontsize{8.5}{9}\selectfont\color{hcsInk}\thepage%
  }%
  \fancyfoot[R]{%
    \sffamily\fontsize{7}{8.5}\selectfont\color{hcsMuted}\@footerright%
  }%
}

\newsavebox{\hcs@fmbox}
\newdimen\hcs@fmheight
\newdimen\hcs@fmcap
\newsavebox{\hcs@herobox}
\newdimen\hcs@heroavail

\newcommand{\hcs@buildfrontmatter}{%
  \thispagestyle{hcsfirst}%
  \vspace*{-18pt}%
  \noindent
  \begin{minipage}[b]{0.48\textwidth}
    \raggedright\hyphenpenalty=10000\exhyphenpenalty=10000
    {\sffamily\bfseries\fontsize{12.5}{13.5}\selectfont\color{hcsGold}\@seriesaccent}\\[-1pt]
    {\sffamily\bfseries\fontsize{14.5}{15.5}\selectfont\color{hcsNavy}\@seriesmain\par}
  \end{minipage}%
  \hfill
  \begin{minipage}[b]{0.48\textwidth}
    \raggedleft
    \ifdefempty{\@paperdate}{%
      \hcs@pillbadge{\@articletype}\\[-3pt]
      {\color{hcsNavy}\rule{\linewidth}{0.9pt}}%
    }{%
      \hcs@pillbadge{\@articletype}\\[-4.5pt]
      {\color{hcsNavy}\rule{\linewidth}{0.9pt}}\\[-3pt]
      {\sffamily\fontsize{8.5}{10.2}\selectfont\color{hcsMuted}\@paperdate}%
    }%
  \end{minipage}

  \ifdefempty{\@paperdate}{\vspace{8pt}}{\vspace{5pt}}

  \noindent
  {\raggedright\sffamily\bfseries\fontsize{17}{20.5}\selectfont\color{hcsInk}\@title\par}
  \vspace{5pt}

  \noindent
  {\raggedright\fontsize{10.5}{13}\selectfont\color{hcsInk}\@author\par}
  \vspace{2.5pt}

  \ifdefempty{\@affiliations}{}{%
    \noindent
    {\raggedright\fontsize{8.2}{10.2}\selectfont\color{hcsMuted}\@affiliations\par}
    \vspace{3.5pt}%
  }

  \ifdefempty{\@suppinfo}{}{%
    \noindent
    \hcs@sbadge\hspace{4pt}%
    {\bfseries\itshape\fontsize{8.2}{9.8}\selectfont\color{hcsInk}\@suppinfo\par}
    \vspace{4pt}%
  }

  \ifdefempty{\@draftnotice}{}{%
    \noindent
    \begin{tcolorbox}[
      enhanced,
      colback=hcsAmberBg,
      colframe=hcsGold!70!black,
      boxrule=0.45pt,
      borderline west={2.4pt}{0pt}{hcsGold},
      arc=0pt,
      left=6pt,right=6pt,top=3pt,bottom=3pt,
      before skip=1pt, after skip=4pt
    ]
      {\sffamily\fontsize{9.0}{11.0}\selectfont\color{hcsInk}\textbf{\color{hcsDarkNavy}Disclosure:}\hspace{4pt}\@draftnotice}
    \end{tcolorbox}
  }

  \begin{tcolorbox}[
    enhanced,
    colback=hcsPanel,
    colframe=hcsPanel,
    boxrule=0pt,
    borderline north={0.9pt}{0pt}{hcsNavy},
    borderline south={0.9pt}{0pt}{hcsNavy},
    arc=0pt,
    left=10pt,right=10pt,top=8pt,bottom=8pt,
    before skip=0pt, after skip=4pt
  ]
    \ifdefempty{\@graphicalabstract}{}{%
      \hcs@heroavail=0.96\linewidth
      \sbox{\hcs@herobox}{\@graphicalabstract}%
      \typeout{HCS_HERO_DIMS:wd=\the\wd\hcs@herobox\space ht=\the\dimexpr\ht\hcs@herobox+\dp\hcs@herobox\relax\space avail=\the\hcs@heroavail}%
      \begin{center}
        \vspace{-2pt}%
        \colorbox{white}{%
          \hspace{3pt}%
          \begin{minipage}[c]{0.96\linewidth}
            \centering
            \vspace{3pt}%
            \usebox{\hcs@herobox}%
            \vspace{3pt}%
          \end{minipage}%
          \hspace{3pt}%
        }%
      \end{center}
      \vspace{4pt}%
    }

    \ifdefempty{\@abstracttext}{}{%
      \noindent
      {\sffamily\bfseries\fontsize{9}{11}\selectfont\color{hcsNavy}ABSTRACT:\hspace{4pt}}%
      {\fontsize{9.2}{11.2}\selectfont\color{hcsInk}\@abstracttext\par}
    }
  \end{tcolorbox}

  \ifdefempty{\@verificationscope}{%
    \ifcsname tbVerificationScope\endcsname
      \renewcommand\@verificationscope{\tbVerificationScope}%
    \fi
  }{}%
  \ifdefempty{\@verificationscope}{}{%
    \noindent
    \begin{tcolorbox}[
      enhanced,
      colback=hcsTint,
      colframe=hcsRule,
      boxrule=0.4pt,
      borderline west={2.2pt}{0pt}{hcsNavy},
      arc=0pt,
      left=6pt,right=6pt,top=3pt,bottom=3pt,
      before skip=1pt, after skip=3pt
    ]
      {\hcs@tbwatchtrue\raggedright\sffamily\fontsize{7.8}{9.6}\selectfont\color{hcsInk}\@verificationscope\par}
    \end{tcolorbox}
  }

  \ifdefempty{\@msccodes}{%
    \ifdefempty{\@keywords}{}{%
      \noindent
      {\sffamily\bfseries\fontsize{7.6}{9.2}\selectfont\color{hcsNavy}Keywords:\hspace{3pt}}%
      {\sffamily\fontsize{7.6}{9.2}\selectfont\color{hcsMuted}\@keywords}%
      \par\vspace{2pt}%
    }%
  }{%
    \noindent
    \ifdefempty{\@classificationlabel}{}{%
      {\sffamily\bfseries\fontsize{7.6}{9.2}\selectfont\color{hcsNavy}\@classificationlabel:\hspace{3pt}}%
    }%
    {\sffamily\fontsize{7.6}{9.2}\selectfont\color{hcsMuted}\@msccodes\ifdefempty{\@keywords}{}{;}}%
    \ifdefempty{\@keywords}{}{%
      \hspace{6pt}{\sffamily\bfseries\fontsize{7.6}{9.2}\selectfont\color{hcsNavy}Keywords:\hspace{3pt}}%
      {\sffamily\fontsize{7.6}{9.2}\selectfont\color{hcsMuted}\@keywords}%
    }%
    \par\vspace{2pt}%
  }

  \vspace{4pt}
}

\renewcommand{\maketitle}{%
  \ifhcs@onecol
    \hcs@buildfrontmatter
  \else
    \setbox\hcs@fmbox\vbox{%
      \hsize=\textwidth
      \linewidth=\textwidth
      \columnwidth=\textwidth
      \hcs@buildfrontmatter
    }%
    \hcs@fmheight=\dimexpr\ht\hcs@fmbox+\dp\hcs@fmbox\relax
    \hcs@fmcap=\hcsmaxfrontmatterfrac\textheight
    \typeout{HCS_FRONTMATTER_HEIGHT=\the\hcs@fmheight/\the\textheight}%
    \ifdim\hcs@fmheight>\hcs@fmcap
      \ClassError{hughes-article}{%
        Page-1 front matter (\the\hcs@fmheight) exceeds \hcsmaxfrontmatterfrac\textheight\space (\the\hcs@fmcap)%
      }{%
        Shorten the abstract (target 150--250 words) or hero graphic height so Page 1 does not clip.%
      }%
    \fi
    \twocolumn[\unvbox\hcs@fmbox]%
  \fi
}

\newcommand*\hcs@secsquare{%
  {\color{hcsNavy}\rule[0.3pt]{5.5pt}{5.5pt}}\hspace{5pt}%
}

\titleformat{\section}[block]
  {\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}
  {\hcs@secsquare\thesection.\hspace{4pt}}
  {0pt}
  {}
\titleformat{name=\section,numberless}[block]
  {\raggedright\sffamily\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsNavy}}
  {\hcs@secsquare}
  {0pt}
  {}
\titlespacing*{\section}{0pt}{10pt plus 2pt minus 2pt}{4pt plus 1pt minus 1pt}

\titleformat{\subsection}[block]
  {\raggedright\bfseries\fontsize{9.5}{11.5}\selectfont\color{hcsInk}}
  {\thesubsection\hspace{0.45em}}
  {0pt}
  {}
\titlespacing*{\subsection}{0pt}{7pt plus 1.5pt minus 1pt}{2pt plus 0.5pt}

\titleformat{\subsubsection}[runin]
  {\bfseries\itshape\fontsize{9.5}{11.5}\selectfont\color{hcsInk}}
  {\thesubsubsection}
  {0.5em}
  {}[.]
\titlespacing*{\subsubsection}{\parindent}{4pt plus 1pt minus 1pt}{4pt}

\newtheoremstyle{hcsplain}
  {5pt}{5pt}{\itshape}{0pt}{\sffamily\bfseries\color{hcsNavy}}{.}{5pt}
  {\thmname{#1}\thmnumber{ #2}\thmnote{ \normalfont\sffamily\color{hcsMuted}(#3)}}

\newtheoremstyle{hcsdef}
  {5pt}{5pt}{\normalfont}{0pt}{\sffamily\bfseries\color{hcsNavy}}{.}{5pt}
  {\thmname{#1}\thmnumber{ #2}\thmnote{ \normalfont\sffamily\color{hcsMuted}(#3)}}

\theoremstyle{hcsplain}
\newtheorem{theorem}{Theorem}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{conjecture}[theorem]{Conjecture}

\theoremstyle{hcsdef}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}

\newtcolorbox{mainresult}[2][]{%
  enhanced,
  breakable,
  colback=hcsTint,
  colframe=hcsRule,
  boxrule=0.4pt,
  borderline west={2.4pt}{0pt}{hcsNavy},
  arc=0pt,
  left=7pt,right=7pt,top=5pt,bottom=5pt,
  before skip=6pt,after skip=6pt,
  fonttitle=\sffamily\bfseries\fontsize{9.2}{11}\selectfont\color{hcsNavy},
  coltitle=hcsNavy,
  attach title to upper={\hspace{5pt}},
  title={#2},
  #1
}

\newtcolorbox{highlightbox}[1][]{%
  enhanced,
  colback=hcsTint,
  colframe=hcsRule,
  boxrule=0.4pt,
  borderline west={2.4pt}{0pt}{hcsNavy},
  arc=0pt,
  left=7pt,right=7pt,top=1pt,bottom=1pt,
  before skip=6pt,after skip=6pt,
  #1
}

\newcounter{hcs@pybox}
\newtcolorbox{pythonbox}[2][]{%
  enhanced,
  code={\refstepcounter{hcs@pybox}},
  colback=hcsTint,
  colframe=hcsRule,
  boxrule=0.4pt,
  borderline west={2.4pt}{0pt}{hcsGold},
  arc=0pt,
  left=6pt,right=6pt,top=4pt,bottom=4pt,
  before skip=6pt,after skip=6pt,
  fonttitle=\sffamily\bfseries\fontsize{8.2}{9.5}\selectfont\color{hcsDarkNavy},
  colbacktitle=hcsTint,
  title={Box~\arabic{hcs@pybox}: #2},
  fontupper=\ttfamily\fontsize{7.6}{9.4}\selectfont,
  #1
}

\newenvironment{wideeq}{%
  \ifhcs@onecol
    \par\vspace{4pt}%
  \else
    \begin{figure*}[t]%
    \hcs@inwideeqtrue
    \noindent{\color{hcsRule}\rule{\textwidth}{0.4pt}}\par\vspace{2pt}%
  \fi
}{%
  \ifhcs@onecol
    \par\vspace{4pt}%
  \else
    \vspace{2pt}\noindent{\color{hcsRule}\rule{\textwidth}{0.4pt}}%
    \end{figure*}%
  \fi
}

\newcommand*\hcs@tbpreloadsizes{5.8,6.2,6.5,6.8,6.9,7,7.0,7.2,7.3,7.4,7.5,%
  7.6,7.8,8,8.0,8.2,8.3,8.4,8.5,8.6,9,9.0,9.2,9.5,10.5,10.8,11.8,12.5,13.5,14.5,%
  15.5,16.5,17,17.5,19.0,20.0}
\newif\ifhcs@tbwatch
\pretocmd{\define@newfont}{%
  \ifhcs@tbwatch\typeout{HCS_TB_LATE_FONT=\expandafter\string\font@name}\fi
}{}{\ClassWarningNoLine{hughes-article}{Cannot watch font loads}}
\newcommand*\hcs@tbpreloadsize[1]{%
  \fontsize{#1}{#1}\selectfont
  \rmfamily\hcs@tbpreloadfaces
  \sffamily\hcs@tbpreloadfaces
  \ttfamily\hcs@tbpreloadfaces
  \normalfont{\hcs@mathglyph x}$x\mathrm{x}\mathit{x}\mathbf{x}\mathsf{x}\mathtt{x}$%
}
\newcommand*\hcs@tbpreloadfaces{%
  \mdseries\upshape x\itshape x\bfseries\upshape x\itshape x\mdseries\upshape
}
\AtBeginDocument{%
  \setbox\z@\hbox{\@for\hcs@size:=\hcs@tbpreloadsizes\do{%
    \expandafter\hcs@tbpreloadsize\expandafter{\hcs@size}}}%
  \typeout{HCS_TB_PRELOAD=\hcs@tbpreloadsizes}%
}

\newif\ifhcs@tbkeeponecol
\newcommand{\hcsTBKeepOneCol}{\global\hcs@tbkeeponecoltrue}
\newenvironment{trustboundarysection}[1][Formal Verification \& Reader's Trust Boundary]{%
  \hcsMarkTBSectionRendered
  \global\hcs@tbwatchtrue
  \global\hcs@tbkeeponecolfalse
  \ifhcs@onecol\else\clearpage\onecolumn\raggedbottom\fi
  \microtypesetup{protrusion=false}%
  \section{#1}%
}{%
  \par\vspace{4pt}%
  \microtypesetup{protrusion=true}%
  \global\hcs@tbwatchfalse
  \ifhcs@onecol\else\ifhcs@tbkeeponecol\else\twocolumn\raggedbottom\fi\fi
}

\newtcolorbox{leandefbox}[2][]{%
  enhanced,
  breakable,
  colback=hcsAmberBg,
  colframe=hcsGold!65!black,
  boxrule=0.45pt,
  borderline west={2.6pt}{0pt}{hcsGold},
  arc=0pt,
  left=7pt,right=7pt,top=4.5pt,bottom=4.5pt,
  before skip=5pt,after skip=5pt,
  fonttitle=\sffamily\bfseries\fontsize{8.4}{9.8}\selectfont\color{hcsDarkNavy},
  colbacktitle=hcsAmberBg,
  title={#2},
  fontupper=\normalfont\fontsize{8.2}{10.0}\selectfont,
  #1
}

\newtcolorbox{leanthmbox}[2][]{%
  enhanced,
  breakable,
  colback=hcsTint,
  colframe=hcsNavy!70!black,
  boxrule=0.45pt,
  borderline west={2.6pt}{0pt}{hcsNavy},
  arc=0pt,
  left=7pt,right=7pt,top=4.5pt,bottom=4.5pt,
  before skip=5pt,after skip=5pt,
  fonttitle=\sffamily\bfseries\fontsize{8.4}{9.8}\selectfont\color{hcsDarkNavy},
  colbacktitle=hcsTint,
  title={#2},
  fontupper=\normalfont\fontsize{8.2}{10.0}\selectfont,
  #1
}

\newtcolorbox{trustflowbox}[2][]{%
  enhanced,
  colback=white,
  colframe=hcsRule,
  boxrule=0.5pt,
  borderline north={1.2pt}{0pt}{hcsNavy},
  arc=0pt,
  left=6pt,right=6pt,top=5pt,bottom=5pt,
  before skip=5pt,after skip=5pt,
  fonttitle=\sffamily\bfseries\fontsize{8.4}{9.8}\selectfont\color{hcsDarkNavy},
  colbacktitle=hcsTint,
  title={#2},
  #1
}

\newtcolorbox{auditstripbox}[2][]{%
  enhanced,
  breakable,
  colback=hcsPanel,
  colframe=hcsRule,
  boxrule=0.45pt,
  borderline west={2.4pt}{0pt}{hcsDarkNavy},
  arc=0pt,
  left=7pt,right=7pt,top=5pt,bottom=5pt,
  before skip=5pt,after skip=5pt,
  fonttitle=\sffamily\bfseries\fontsize{8.4}{9.8}\selectfont\color{hcsDarkNavy},
  colbacktitle=hcsTint,
  title={#2},
  #1
}

\newsavebox{\hcs@linebox}
\newcommand{\hcsleanline}[1]{%
  \sbox{\hcs@linebox}{{\ttfamily\fontsize{7.5}{9.4}\selectfont #1}}%
  \ifdim\wd\hcs@linebox>\linewidth
    \global\hcs@verboverflowtrue
  \fi
  \ifdim\wd\hcs@linebox>\hcs@maxverbwidth
    \global\hcs@maxverbwidth=\wd\hcs@linebox
    \global\hcs@availverbwidth=\linewidth
  \fi
  \noindent\usebox{\hcs@linebox}\par
}

\newcommand{\hcs@pillfont}{\fontsize{6.8}{7.8}\selectfont}
\newcommand{\hcsScopePillSize}{\def\hcs@pillfont{\fontsize{7.4}{8.4}\selectfont}}
\newcommand{\hcs@pill}[4]{%
  \tcbox[
    on line,
    boxsep=1.2pt,
    left=3pt,right=3pt,top=1pt,bottom=1pt,
    arc=1.5pt,
    boxrule=0.45pt,
    colback=#1,
    colframe=#2,
    coltext=#3,
    tcbox raise base
  ]{\sffamily\bfseries\hcs@pillfont #4}%
}

\newcommand{\tierlean}{\hcs@pill{hcsNavy}{hcsDarkNavy}{white}{Lean Kernel}}
\newcommand{\tiernative}{\hcs@pill{hcsAmberInk}{hcsGold!70!black}{white}{Lean + Native}}
\newcommand{\tiercert}{\hcs@pill{hcsGold}{hcsAmberInk}{white}{Lean + Cert}}
\newcommand{\tiercertonly}{\hcs@pill{hcsDarkNavy!75}{hcsDarkNavy}{white}{Cert Only}}
\newcommand{\tierwritten}{\hcs@pill{hcsMuted}{hcsInk!60}{white}{Written}}
\newcommand{\tierexternal}{\hcs@pill{hcsMuted}{hcsInk!60}{white}{External}}
\newcommand{\tierconditional}{\hcs@pill{hcsConditional}{hcsConditional!70!black}{white}{Lean (conditional)}}
\newcommand{\tierimplication}{\hcs@pill{hcsImplication}{hcsImplication!70!black}{white}{Lean (implication)}}
\newcommand{\tieropen}{\hcs@pill{hcsPanel}{hcsPanel}{hcsMuted}{Unsettled}}

\newcommand{\auditpass}[1]{\hcs@pill{hcsGreenBg}{hcsGreen}{hcsGreen}{PASS: #1}}
\newcommand{\auditwarn}[1]{\hcs@pill{hcsAmberBg}{hcsAmberInk}{hcsAmberInk}{WARN: #1}}
\newcommand{\auditfail}[1]{\hcs@pill{hcsRedBg}{hcsRed}{hcsRed}{FAIL: #1}}
\newcommand{\auditna}[1]{\hcs@pill{hcsPanel}{hcsMuted}{hcsMuted}{N/A: #1}}

\newcommand{\statuspass}[1]{\hcs@pill{hcsGreenBg}{hcsGreen}{hcsGreen}{#1}}
\newcommand{\statuswarn}[1]{\hcs@pill{hcsAmberBg}{hcsAmberInk}{hcsAmberInk}{#1}}
\newcommand{\statusfail}[1]{\hcs@pill{hcsRedBg}{hcsRed}{hcsRed}{#1}}
\newcommand{\statusna}[1]{\hcs@pill{hcsPanel}{hcsMuted}{hcsMuted}{#1}}

\newcommand{\hcs@attestcolor}[2]{%
  \extractcolorspec{#2}{\hcs@cspec}%
  \expandafter\convertcolorspec\hcs@cspec{RGB}{\hcs@crgb}%
  \typeout{HCS_ATTEST_COLOR:#1:#2=\hcs@crgb}%
}

\newcommand{\hcs@attestmeaning}[2]{%
  \typeout{HCS_M_BEGIN:#1}%
  \typeout{\meaning#2}%
  \typeout{HCS_M_END:#1}%
}

\newcommand{\hcs@attestall}[1]{%
  \typeout{HCS_ATTEST_STAGE:#1}%
  \typeout{HCS_ATTEST_GROUPLEVEL:#1=\the\currentgrouplevel}%
  \hcs@attestmeaning{hcs@pill}{\hcs@pill}%
  \hcs@attestmeaning{auditpass}{\auditpass}%
  \hcs@attestmeaning{auditwarn}{\auditwarn}%
  \hcs@attestmeaning{auditfail}{\auditfail}%
  \hcs@attestmeaning{auditna}{\auditna}%
  \hcs@attestmeaning{statuspass}{\statuspass}%
  \hcs@attestmeaning{statuswarn}{\statuswarn}%
  \hcs@attestmeaning{statusfail}{\statusfail}%
  \hcs@attestmeaning{statusna}{\statusna}%
  \hcs@attestmeaning{tierlean}{\tierlean}%
  \hcs@attestmeaning{tiernative}{\tiernative}%
  \hcs@attestmeaning{tiercert}{\tiercert}%
  \hcs@attestmeaning{tiercertonly}{\tiercertonly}%
  \hcs@attestmeaning{tierwritten}{\tierwritten}%
  \hcs@attestmeaning{tierexternal}{\tierexternal}%
  \hcs@attestmeaning{tierconditional}{\tierconditional}%
  \hcs@attestmeaning{tierimplication}{\tierimplication}%
  \hcs@attestmeaning{tieropen}{\tieropen}%
  \hcs@attestmeaning{leandefbox}{\leandefbox}%
  \hcs@attestmeaning{leanthmbox}{\leanthmbox}%
  \hcs@attestmeaning{trustboundarysection}{\trustboundarysection}%
  \hcs@attestmeaning{endtrustboundarysection}{\endtrustboundarysection}%
  \hcs@attestmeaning{auditstripbox}{\auditstripbox}%
  \hcs@attestmeaning{trustflowbox}{\trustflowbox}%
  \hcs@attestmeaning{hcsleanline}{\hcsleanline}%
  \hcs@attestcolor{#1}{hcsGreen}%
  \hcs@attestcolor{#1}{hcsGreenBg}%
  \hcs@attestcolor{#1}{hcsAmberInk}%
  \hcs@attestcolor{#1}{hcsAmberBg}%
  \hcs@attestcolor{#1}{hcsGold}%
  \hcs@attestcolor{#1}{hcsRed}%
  \hcs@attestcolor{#1}{hcsRedBg}%
  \hcs@attestcolor{#1}{hcsNavy}%
}

\newcommand{\hcsTrustAttest}[1]{\hcs@attestall{#1}}

\AtEndDocument{%
  \hcs@attestall{enddoc}%
  \typeout{HCS_ATTEST_RENDERED:loaded=\ifhcs@tbloaded 1\else 0\fi\space scope=\ifhcs@tbscoperendered 1\else 0\fi\space section=\ifhcs@tbsectionrendered 1\else 0\fi}%
  \typeout{HCS_ATTEST_VERBATIM_WIDTH:max=\the\hcs@maxverbwidth\space avail=\the\hcs@availverbwidth\space overflow=\ifhcs@verboverflow 1\else 0\fi}%
  \ifhcs@tbloaded
    \ifhcs@tbsectionrendered\else
      \ClassError{hughes-article}{%
        trust-boundary.gen.tex was loaded without rendering the Trust Boundary section%
      }{%
        Invoke \string\tbFullTrustBoundarySection\space in the manuscript body.%
      }%
    \fi
  \fi
}

\DeclareCaptionFont{hcscap}{\fontsize{8.3}{10.2}\selectfont\color{hcsInk}}
\DeclareCaptionFont{hcslab}{\bfseries\fontsize{8.3}{10.2}\selectfont\color{hcsInk}}

\captionsetup{
  font=hcscap,
  labelfont=hcslab,
  labelsep=period,
  justification=justified,
  singlelinecheck=false,
  skip=5pt
}

\AtEndEnvironment{figure*}{%
  \ifhcs@inwideeq\else
    \vspace{3pt}\noindent{\color{hcsNavy}\rule{\textwidth}{0.7pt}}%
  \fi
}

\newcommand{\tablesubhead}[2]{%
  \multicolumn{#1}{c}{\cellcolor{hcsTint}\sffamily\bfseries\fontsize{8}{9.5}\selectfont\color{hcsDarkNavy}#2}\\
}

\newcommand{\hcstoprule}{\arrayrulecolor{hcsNavy}\toprule[1.1pt]\arrayrulecolor{black}}
\newcommand{\hcsbottomrule}{\arrayrulecolor{hcsNavy}\bottomrule[1.1pt]\arrayrulecolor{black}}

\renewcommand{\refname}{References}
\renewcommand{\@biblabel}[1]{[#1]}
\newif\ifhcs@bibmulticol
\renewenvironment{thebibliography}[1]{%
  \if@twocolumn
    \hcs@bibmulticolfalse
    \section*{\refname}%
  \else
    \hcs@bibmulticoltrue
    \setlength{\columnsep}{14pt}%
    \setlength{\multicolsep}{4pt plus 1pt minus 1pt}%
    \begin{multicols}{2}[\section*{\refname}]%
  \fi
  \list{\@biblabel{\@arabic\c@enumiv}}{%
    \settowidth\labelwidth{\@biblabel{#1}}%
    \leftmargin\labelwidth
    \advance\leftmargin\labelsep
    \setlength{\topsep}{2pt}%
    \setlength{\itemsep}{0.8pt}%
    \setlength{\parsep}{0pt}%
    \fontsize{8.0}{9.4}\selectfont
    \usecounter{enumiv}%
    \let\p@enumiv\@empty
    \renewcommand\theenumiv{\@arabic\c@enumiv}%
  }%
  \raggedright\clubpenalty4000\widowpenalty4000\interlinepenalty10000%
  \sfcode`\.\@m
}{%
  \endlist
  \ifhcs@bibmulticol
    \end{multicols}%
  \fi
}

\newcommand{\datesbox}[2]{%
  \vspace{4pt}\noindent{\color{hcsNavy}\rule{\columnwidth}{0.5pt}}\\[2pt]
  {\sffamily\fontsize{7.5}{9.2}\selectfont\color{hcsMuted}%
    \textbf{Drafted:} #1\quad\textbf{Updated:} #2}%
}

\endinput
