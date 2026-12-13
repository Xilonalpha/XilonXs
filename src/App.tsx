/**
 * @license
 * SPDX-License-Identifier: Apache-2.0
 */

import { useState } from 'react';
import {
  BookOpen,
  Cpu,
  LineChart,
  Scale,
  Archive,
  Download,
} from 'lucide-react';
import {
  ScientificAuditView,
  type WorkbenchSection,
} from './components/ScientificAuditView';
import { CdclSatWorkbench } from './components/CdclSatWorkbench';
import { ScalingAndCounterexamplesView } from './components/ScalingAndCounterexamplesView';
import { ExactAlgebraLeanView } from './components/ExactAlgebraLeanView';
import { ResearchArchiveView } from './components/ResearchArchiveView';

import { UnifiedLabView } from './components/UnifiedLabView';
type AppSection = WorkbenchSection | 'unified';

const NAV_ITEMS: Array<{
  id: AppSection;
  label: string;
  icon: typeof BookOpen;
}> = [
  { id: 'unified', label: 'Laborator Unificat', icon: Cpu },
  { id: 'audit', label: 'Audit Științific', icon: BookOpen },
  { id: 'sat-cdcl', label: 'Motor CDCL & RUP', icon: Cpu },
  { id: 'scaling', label: 'Scalare & Contraexemple', icon: LineChart },
  { id: 'algebra-lean', label: 'Algebră ℚ & Farkas', icon: Scale },
  { id: 'archive', label: 'Arhivă Reproductibilă', icon: Archive },
];

const SECTION_TITLES: Record<AppSection, string> = {
  unified: 'Laborator matematic unificat',
  audit: 'Audit Științific și Direcții Deschise',
  'sat-cdcl': 'Motor SAT CDCL, RUP/DRAT și Export SMT/Lean 4',
  scaling: 'Experimente Asimptotice și Căutare Combinatorică',
  'algebra-lean': 'Aritmetică Rațională Exactă ℚ și Certificate Farkas',
  archive: 'Arhivă Reproductibilă (experiments.jsonl)',
};

export default function App() {
  const [activeSection, setActiveSection] = useState<AppSection>('audit');

  return (
    <div className="min-h-screen flex bg-[#F8FAFC] text-[#0F172A]">
      {/* Left Sidebar Navigation (256px desktop) */}
      <aside className="hidden lg:flex lg:w-64 lg:flex-col border-r border-slate-200 bg-white shrink-0">
        <div className="h-16 px-6 flex items-center border-b border-slate-200">
          <span className="font-serif text-lg font-semibold tracking-tight text-slate-900 whitespace-nowrap">
            XILONAI
          </span>
        </div>

        <nav aria-label="Module cercetare" className="flex-1 p-4 space-y-1">
          {NAV_ITEMS.map((item) => {
            const Icon = item.icon;
            const isActive = activeSection === item.id;
            return (
              <button
                key={item.id}
                onClick={() => setActiveSection(item.id)}
                className={`w-full flex items-center gap-3 px-3.5 py-2.5 text-sm font-medium rounded-lg transition-colors text-left whitespace-nowrap ${
                  isActive
                    ? 'bg-[#1E3A8A] text-white'
                    : 'text-slate-600 hover:text-slate-900 hover:bg-slate-100'
                }`}
              >
                <Icon className="w-4 h-4 shrink-0" aria-hidden="true" />
                <span className="truncate">{item.label}</span>
              </button>
            );
          })}
        </nav>

        <div className="p-4 border-t border-slate-200 text-xs text-slate-500 space-y-1">
          <div className="font-medium text-slate-800">P versus NP Research</div>
          <div>Clay Mathematics Institute · 1.000.000 $</div>
        </div>
      </aside>

      {/* Main Content Area */}
      <div className="flex-1 flex flex-col min-w-0">
        {/* Top Header */}
        <header className="h-16 bg-white border-b border-slate-200 px-6 md:px-8 flex items-center justify-between gap-6 shrink-0">
          <div className="flex items-center gap-2 text-xs md:text-sm min-w-0">
            <span className="font-serif font-semibold text-slate-900 lg:hidden whitespace-nowrap">
              XILONAI
            </span>
            <span className="text-slate-300 lg:hidden" aria-hidden="true">
              /
            </span>
            <span className="text-slate-500 hidden sm:inline whitespace-nowrap">
              XILONAI
            </span>
            <span className="text-slate-300 hidden sm:inline" aria-hidden="true">
              /
            </span>
            <span className="font-medium text-slate-900 truncate">
              {SECTION_TITLES[activeSection]}
            </span>
          </div>

          <a
            href="/api/research/archive/export"
            className="inline-flex items-center gap-2 px-4 py-2 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] rounded-lg transition-colors whitespace-nowrap shrink-0"
          >
            <Download className="w-3.5 h-3.5" aria-hidden="true" />
            <span>Exportă arhiva</span>
          </a>
        </header>

        {/* Mobile Navigation Strip */}
        <div className="lg:hidden bg-white border-b border-slate-200 px-4 py-2 flex items-center gap-1.5 overflow-x-auto">
          {NAV_ITEMS.map((item) => {
            const isActive = activeSection === item.id;
            return (
              <button
                key={item.id}
                onClick={() => setActiveSection(item.id)}
                className={`px-3 py-1.5 text-xs font-medium rounded-md whitespace-nowrap shrink-0 ${
                  isActive
                    ? 'bg-[#1E3A8A] text-white'
                    : 'text-slate-600 hover:text-slate-900 bg-slate-100'
                }`}
              >
                {item.label}
              </button>
            );
          })}
        </div>

        {/* Workspace Viewport */}
        <main className="flex-1 p-6 md:p-8 max-w-[1280px] w-full mx-auto">
          {activeSection === 'audit' && (
            <ScientificAuditView onNavigate={setActiveSection} />
          )}
          {activeSection === 'unified' && <UnifiedLabView />}
          {activeSection === 'sat-cdcl' && <CdclSatWorkbench />}
          {activeSection === 'scaling' && <ScalingAndCounterexamplesView />}
          {activeSection === 'algebra-lean' && <ExactAlgebraLeanView />}
          {activeSection === 'archive' && <ResearchArchiveView />}
        </main>
      </div>
    </div>
  );
}
